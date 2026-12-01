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

(* A term run alone, what holds where it leaves, and what its
   rebuilding does there: the two conditions that the rules for
   Simplify's way down and way up are stated with. A lemma of the
   model.

   This file names the model only; it moves to the model's folder
   later. It is to be reviewed: the definitions and the
   statements.

   A term run from no continuation ([alone]) leaves where it applies a
   continuation that it does not bind (FlambdaRunUnderSpec.v says what
   the run from other continuations is then). A run starts from a
   state of the machine and ONE valuation that satisfies the typing
   environment and has a property [good] that the way down keeps
   ([starts]). With the property that every valuation has
   ([good_always]) and the valuation hidden, that is
   FlambdaTypingEnvSpec.env_satisfies_strictly.

   EVERY JUDGEMENT ABOUT THE RUN OF A TERM OR OF A DEFINING EXPRESSION
   IS FROM A START IN RANGE ([start_in_range], [named_run_in_range]):
   the numbers of the term, of the values of the variables, of the
   code that the static environment binds, of what its symbols are
   bound to and of the cells of the heap are numbers that the
   compiler's can be (FlambdaRangeSpec.state_in_range): the tags
   of the blocks, and the constants in the range of their kind. (The
   judgements about one state and no run ask no range: [simple_as],
   [arm_starts], [arm_not_taken]. [application_starts] is about one
   state too; it supposes that the values of the arguments are in
   range, and nothing else of range.) The model's
   machine makes a block with any integer as its tag and does not
   test it; the types speak of tags from 0 to 255 only. THE DECISION
   D23 OF THE MODEL is that such tags are ruled out by the
   well-formedness of the unit and not by the machine; the model's
   index has it as "Decided": a choice made for the proof, which the
   human may overrule. (That a constant is in the range of its kind
   is the decision D13 of the model, which is ruled.) A unit whose
   numbers are in range starts in range and a step keeps it
   (FlambdaRangeSpec.step_in_range_statement), so the refinement of
   two units has one premise for it, the model's whole check of
   numbers: [numbers_in_range] of the source unit, which is a part of
   the well-formedness of a unit
   (FlambdaWellFormedSpec.well_formed_unit).

   THAT RANGE IS OF THE MACHINE. A valuation also gives values to the
   variables that exist only in types, of which the machine says
   nothing; and the join of environments asks three things of the
   run at a use (FlambdaJoinInTermsSpec.run_with_values): that the
   static environment is valid, that every variable that the use
   knows has a value in the valuation, and that the blocks that
   those variables hold have tags in range. The last two come
   through [good]: [with_range] is, with another property, that the
   static environment is in range (the numbers of every code that it
   binds, and what every symbol is bound to:
   FlambdaRangeSpec.statics_in_range) and the valuation gives every
   variable that the environment knows a value in range
   ([known_in_range]). That is not the join's condition: it gives
   those two parts of it, and asks more of numbers (every number of
   the values in range, not the tags of blocks only); that the
   static environment is valid is not in it (it is another property,
   which the start of a unit has too:
   [refines_from_valid_unit_statement]). The rules keep it, each
   under its premises: a variable defined, parameters bound and the
   variable of a [Let] come in with values in range; an environment
   that is not named (the answer of an equation or of a meet) keeps
   it where it knows no variable that the environment given did not.
   A meet that defines a variable owes the range of the value that
   it chooses for the variable, and nothing here gives that.

   THE TOP IS ABOUT A UNIT, AND NO RULE OF THIS FILE DEFINES A SYMBOL.
   [refines_from_unit_statement] and the statements like it
   conclude FlambdaImportsSpec.unit_refines, the model's refinement
   of two units run from their imports. That is weaker than
   FlambdaSemanticsSpec.expr_refines (from every state), which the
   model's theorem of its own pass concludes: it is a statement about
   a unit, and not about a term in any context. (The model's file of
   it says in its head that it is a prototype. The model's [refines]
   is the strict relation: at an exit the two heaps are to be equal.
   By the model's decision D40 a refinement observes neither
   unreachable garbage nor which location a cell is at; the relation
   that observes neither
   (FlambdaUpToLocationsSpec.refines_up_to_locations) stands beside
   [refines], which implies it. Every rule here that concludes a
   refinement concludes the strict one. By D57 the static environments
   are not compared.) No rule of this file defines a symbol: the rules
   for a [Let_static] are in FlambdaModelLetStaticSpec.v (a group that
   binds no code). In all those statements but one the unit starts under
   the environment that knows nothing, which defines no symbol; so under
   the environments that the rules of this file name from that start, a
   symbol is no [Simple] that may occur in terms, and the rules cover
   the terms that name no symbol where a rule asks for such a [Simple].
   The one, [refines_from_start_unit_statement], is at any environment
   under which the start of the unit is a start: it may know the symbols
   that the unit imports, and that start is its premise.

   - THE WAY DOWN: [exits_shown good tenv e k uses]. Every exit of [e]
     by [k] is one of the uses recorded: for SOME variables in range
     and a valuation that is good, a run starts under the environment
     of the use, and the arguments of the use have the values of the
     exit. What is kept from the place where [k] is bound, an
     environment further out than [tenv], is said through [good]
     ([within]; [within_all] for a list of such places). It speaks
     of the exits where the handler of [k]
     starts: those whose values are of the kinds of its parameters and
     of what it states of them. A join turns it into [exits_admit]: at
     every such exit, a handler defined where the run started starts
     under its environment.
   - THE WAY UP: [rebuilt_under good tenv after e e']. [e'] is a right
     rebuilding of [e] where the continuations that [e] does not bind
     have become what [after] says. [after] gives, for an exit of [e],
     the ways in which [e'] may end there: by an exit, with the world
     that it leaves, or by going wrong. The judgement holds of any
     [after], and says only that [e'] ends as [after] permits. What a
     caller MEANS [after] to be is how the term around ends after
     that exit; so meant, it permits [e'] to go wrong at an exit only
     where the term around goes wrong after it. No definition asks
     that of [after].

   The statements: at [answers_same] the way up is a refinement from
   every continuation environment ([expr_refines_from]), which at
   [good_always] is FlambdaTypingEnvRefinementSpec.expr_refines_under
   for the states whose static code is closed, and from the
   environment that knows nothing the refinement of two units run from
   their imports (FlambdaImportsSpec.unit_refines); the rules of an
   [Apply_cont]; the rules of a non-recursive [Let_cont] whose handler
   keeps its parameters; a term that goes wrong from every start; the
   rules of a [Let], kept or removed, with the three ways in which the
   environment follows it (FlambdaTypingEnvRefinementSpec.v); the
   rules of a [Switch], each arm under its own environment: kept, with
   arms removed, or become one term; the rules of a non-recursive
   [Let_cont] whose handler loses parameters that it does not use,
   with their arguments where it is applied; and that the rules keep,
   with any other property, that a tag is the tag of no immediate
   (FlambdaModelTagsSpec.v), which the claims about the compiler's
   meet are made of; and, last, what a start is, stated so that no
   proof need unfold it, and the rules that give a start under an
   environment that is not named: one known only by what the answer
   of an equation or of a meet means; and the rules of a non-recursive
   [Let_cont] whose handler has become one application, where its
   uses go where that application goes and the [Let_cont] is gone;
   and that the rules keep, with any other property, that the
   valuation gives every variable that the environment knows a value
   in range, with the world of an exit from a start in range; and
   the rules of a non-recursive [Let_cont] whose handler is put where
   its one application is, on the way up and on the way down; the
   rules of a recursive [Let_cont] of which each handler has one
   environment or none, and each that has one is kept and rebuilt
   under it, on the way up and on the way down; the
   answers that permit every ending at an exit, for a continuation
   that has become unreachable: an [Apply_cont] of it rebuilt to any
   term, and a non-recursive [Let_cont] whose handler is rebuilt to
   [Invalid], gone; the answers of a continuation that stays which
   permit every ending where its handler does not accept the values
   of an exit, with the rule of the [Let_cont] under them; a
   non-recursive [Let_cont] that is not made again: no use of its
   continuation, a rebuilt body that is one application of it, or
   one in which it is not free; a unit from an environment that is
   not the empty one, the property that the static environment is
   valid at the start of a unit, and a judgement at a stronger
   property; an [Apply_cont] whose arguments are mapped, put in
   another order, or whose first is replaced by a constant; and,
   last, the property with a list of outer places kept, for a way
   down that says the exits of each term with every outer place
   kept.

   Not covered. The world of an exit has the static environment
   (FlambdaExitWorldSpec.exit_world), and [answers_same] asks the same
   world: a handler that runs after the exit reads the static
   environment. So where a rebuilding is judged at [answers_same]
   and an exit of the rebuilt term answers an exit of the term, the
   two from one start that the judgement counts, the two worlds are
   the same, static environment included: a rebuilt term that has
   bound other statics than the term where it so leaves (code
   rewritten, a constant lifted) is not at [answers_same]. Nothing is
   said of the static environments where the term goes wrong, nor of
   what a run binds that does not leave. And a
   [Let] is removed here only if its defining expression changes no
   heap: for one that allocates the model has a statement under
   another relation, its refinement up to locations
   (FlambdaUpToLocationsMachineSpec.unused_let_up_to_locations_statement,
   decision D40). Its premises: the variable is not free in the body,
   and the defining expression has at most generative effects
   (FlambdaHeapSpec.named_at_most_generative_effects). It is from the
   states whose heap binds every location that the state holds
   (FlambdaUpToLocationsSpec.expr_refines_up_to_locations).
   A match on a block that has an identity (a constructor with a
   mutable field, a unique block) is not covered: such a block is a
   location of the heap, the run of [Get_tag] has a value on it, and
   neither the relation nor the type of a variant holds of a location
   (no head of a value that is not null does; the unknown type of
   values does). The rule of the [Let] of [Get_tag]
   ([let_starts_get_tag_statement]) has the premise that [Get_tag]
   reads no location. That the tag of the block is a tag,
   which the machine does not test, is had from the start in range.

   The masks of the parameters that a handler loses, and what it is
   for a mask to fit a handler, are those of
   FlambdaModelParamsDroppedSpec.v, which this file requires; so are
   the definitions of FlambdaModelTagsSpec.v.

   The proofs are in FlambdaModelExitsProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaBindersSpec FlambdaRunUnderSpec
  FlambdaImportsSpec FlambdaNominalSpec FlambdaUnusedParamsSpec
  FlambdaWellFormedSpec FlambdaRangeSpec FlambdaForwardSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvKindedSpec FlambdaTypingEnvRefinementSpec
  FlambdaSimplifyPassSpec FlambdaSimplifyPrimitivesSpec FlambdaMeetSpec.
From OxCamlFlambda2 Require FlambdaApplySpec FlambdaClosuresSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec.
Import ListNotations.

(* ======================================================================== *)
(* A term run alone, and where a run starts                                 *)
(* ======================================================================== *)

(* From no continuation: an application of a continuation that the term
   does not bind is an exit of the run. *)
Definition alone (e : expr) (vars : env) (statics : static_env) (hp : heap)
    (rd : read_record) : state :=
  State e vars [] statics hp rd.

(* The property that every valuation has. *)
Definition good_always : Typing_env.t -> static_env -> env -> Prop :=
  fun _ _ _ => True.

(* A run starts under [tenv]: the machine binds the variables that may
   occur in terms, and the valuation satisfies [tenv] strictly, gives
   those variables the values that the machine has for them, and is
   [good]. *)
Definition starts (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (statics : static_env) (vars valuation : env)
    : Prop :=
  bound_in_terms tenv vars
  ∧ typing_env_satisfied_strictly statics valuation tenv
  ∧ agrees_in_terms tenv valuation vars
  ∧ good tenv statics valuation.

(* With the property that every valuation has, and the valuation
   hidden, it is strict satisfaction. *)
Definition starts_always_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env),
    (∃ valuation : env, starts good_always tenv statics vars valuation)
    <-> env_satisfies_strictly tenv statics vars.

(* THE START IS IN RANGE: every number of the term, every value of the
   variables, the static environment (the numbers of every code that
   it binds, and what every symbol is bound to) and every cell of the
   heap is in range (FlambdaRangeSpec.v). It is
   FlambdaRangeSpec.state_in_range of the term run alone
   ([start_in_range_alone_statement]). *)
Definition start_in_range (e : expr) (vars : env) (statics : static_env)
    (hp : heap) : Prop :=
  numbers_in_range e = true
  ∧ env_in_range vars
  ∧ statics_in_range statics
  ∧ heap_in_range hp.

Definition start_in_range_alone_statement : Prop :=
  ∀ (e : expr) (vars : env) (statics : static_env) (hp : heap)
    (rd : read_record),
    start_in_range e vars statics hp
    <-> state_in_range (alone e vars statics hp rd).

(* A DEFINING EXPRESSION HAS RUN IN RANGE: the state where it ran, the
   value that it gave and the heap that it left are in range. Nothing
   is asked of the defining expression itself: where the [Let] is from
   a start in range, its defining expression is in range, and then
   what it gives is (FlambdaRangeSpec.exec_prim_in_range_statement for
   a primitive); another expression that gives the same from there is
   under the same condition. *)
Definition named_run_in_range (vars : env) (statics : static_env)
    (hp : heap) (v : value) (hp' : heap) : Prop :=
  env_in_range vars
  ∧ statics_in_range statics
  ∧ heap_in_range hp
  ∧ value_in_range v = true
  ∧ heap_in_range hp'.

(* The two conditions, stated so that no proof need unfold them. *)
Definition start_in_range_parts_statement : Prop :=
  ∀ (e : expr) (vars : env) (statics : static_env) (hp : heap),
    start_in_range e vars statics hp
    <-> numbers_in_range e = true
        ∧ env_in_range vars
        ∧ statics_in_range statics
        ∧ heap_in_range hp.

Definition named_run_in_range_parts_statement : Prop :=
  ∀ (vars : env) (statics : static_env) (hp : heap) (v : value) (hp' : heap),
    named_run_in_range vars statics hp v hp'
    <-> env_in_range vars
        ∧ statics_in_range statics
        ∧ heap_in_range hp
        ∧ value_in_range v = true
        ∧ heap_in_range hp'.

(* The tag of a block that a name holds is a tag, whether the block
   was made by a primitive or is what a symbol is bound to. *)
Definition block_tag_in_range_statement : Prop :=
  ∀ (vars : env) (statics : static_env) (n : name) (w : value) (tag : Z)
    (fields : list value),
    env_in_range vars ->
    statics_in_range statics ->
    value_of_name vars n = Some w ->
    block_of statics w = Some (tag, fields) ->
    is_tag tag.

(* ======================================================================== *)
(* The way down                                                             *)
(* ======================================================================== *)

(* Every exit of the term by [k] with values of the kinds that the
   handler of [k] gives its parameters, and of what it states of them
   ([metadata]), is one of the uses recorded for [k]: there are a use
   of the list, some variables and a valuation such that a run starts
   from those variables under the environment of the use, with the
   static environment of the exit, the arguments of the use have under
   them the values of the exit, and every value that the variables
   hold is in range. (The machine applies a handler to no other
   values: FlambdaSemanticsSpec.apply_cont_value.)

   THE VARIABLES OF A USE ARE SOME VARIABLES. The world of an exit has
   no variables, and nothing here says that they are those of the
   machine where the term left. What is said of them is the three
   things above. So they bind what may occur in terms under the
   environment of the use, to the values that the valuation gives;
   and, the values of the exit being in range (the exit is of a run
   from a start in range: [exit_in_range_statement]), a handler that
   is run from them, with its parameters bound to the values of the
   exit, has its variables in range. What ties the valuation of a use
   to the place where the continuation is bound is [good], at
   [within]. *)
Definition exits_shown (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (e : expr) (k : continuation)
    (metadata : handler_metadata)
    (uses : list (Typing_env.t * list simple)) : Prop :=
  ∀ (vars : env) (statics : static_env) (hp : heap) (rd : read_record)
    (w : exit_world) (valuation : env),
    starts good tenv statics vars valuation ->
    static_code_closed statics ->
    start_in_range e vars statics hp ->
    exits_world (alone e vars statics hp rd) w ->
    exit_cont w = k ->
    map kind_of_value (exit_values w) = hm_params_kinds metadata ->
    values_of_subkinds (exit_statics w) (exit_values w)
      (hm_params_subkinds metadata)
    = true ->
    ∃ (use : Typing_env.t * list simple) (vars_use valuation' : env),
      use ∈ uses
      ∧ starts good (fst use) (exit_statics w) vars_use valuation'
      ∧ eval_simples vars_use (snd use) = Some (exit_values w)
      ∧ env_in_range vars_use.

(* The list may be made longer. *)
Definition exits_shown_included_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (e : expr) (k : continuation) (metadata : handler_metadata)
    (uses uses' : list (Typing_env.t * list simple)),
    (∀ use : Typing_env.t * list simple, use ∈ uses -> use ∈ uses') ->
    exits_shown good tenv e k metadata uses ->
    exits_shown good tenv e k metadata uses'.

(* A property of valuations that keeps what an outer place knew: the
   valuation is [good], and it still satisfies [outer] strictly and
   gives its variables of terms the values of [vars_outer], which
   satisfied [outer] earlier. At this property [exits_shown] says that
   the valuation of a use satisfies the environment where the
   continuation is bound, which a join asks. *)
Definition within (good : Typing_env.t -> static_env -> env -> Prop)
    (outer : Typing_env.t) (vars_outer : env)
    : Typing_env.t -> static_env -> env -> Prop :=
  fun (tenv : Typing_env.t) (statics : static_env) (valuation : env) =>
    good tenv statics valuation
    ∧ typing_env_satisfied_strictly statics valuation outer
    ∧ agrees_in_terms outer valuation vars_outer.

(* Every exit of the term by [k] admits [target] for a handler with
   these parameters defined where the run started: with the parameters
   bound to the values of the exit, of the kinds that the handler
   gives and of what it states of them, a run starts under [target],
   with the static environment of the exit and a valuation that is
   [good']. *)
Definition exits_admit (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (e : expr) (k : continuation)
    (params : list variable) (metadata : handler_metadata)
    (target : Typing_env.t) : Prop :=
  ∀ (vars : env) (statics : static_env) (hp : heap) (rd : read_record)
    (w : exit_world) (handler_vars valuation : env),
    starts good tenv statics vars valuation ->
    static_code_closed statics ->
    start_in_range e vars statics hp ->
    exits_world (alone e vars statics hp rd) w ->
    exit_cont w = k ->
    map kind_of_value (exit_values w) = hm_params_kinds metadata ->
    values_of_subkinds (exit_statics w) (exit_values w)
      (hm_params_subkinds metadata)
    = true ->
    bind_params params (exit_values w) vars = Some handler_vars ->
    ∃ valuation' : env,
      starts good' target (exit_statics w) handler_vars valuation'.

(* One application admits [target] for a handler with these parameters
   defined at the application itself: with the parameters bound, over
   the variables of the application, to the values of its arguments, a
   run starts under [target]. It is for a handler that is put where
   its one application is, and is simplified under the environment of
   that application; [exits_admit] need not hold of such an
   environment, which has in terms the variables bound between the
   [Let_cont] and the application, and a handler started where the
   [Let_cont] is does not bind them. (It holds of any environment
   where the term has no such exit from a start.)

   THE VALUES OF THE ARGUMENTS ARE SUPPOSED IN RANGE (the hypothesis
   [forallb value_in_range vs = true]). So the definition asks less
   of an environment than it would without that hypothesis: nothing
   is asked of [target] where a value is out of range. It is needed.
   An argument may be a constant, and the start at the application
   says nothing of the value of a constant: with [good'] a property
   that has [known_in_range] ([with_range]), who shows the definition
   of an environment OWES a valuation for [target] that gives every
   parameter that [target] knows a value in range, and for a
   parameter whose argument is a constant nothing but this hypothesis
   says that the value is in range. The rules
   that take the definition have the hypothesis: the values are those
   of the arguments of an application run from a start in range, or
   those of an exit of a run from such a start
   ([exit_in_range_statement]).

   (FlambdaSimplifyPassSpec.application_admits is this with
   [good_always] twice and the valuations hidden, and it supposes
   nothing of what the handler states nor of the range of the values:
   it asks more of an environment.) *)
Definition application_starts
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (params : list variable) (metadata : handler_metadata)
    (tenv_use : Typing_env.t) (args : list simple) (target : Typing_env.t)
    : Prop :=
  ∀ (statics : static_env) (vars valuation : env) (vs : list value)
    (handler_vars : env),
    starts good tenv_use statics vars valuation ->
    eval_simples vars args = Some vs ->
    map kind_of_value vs = hm_params_kinds metadata ->
    values_of_subkinds statics vs (hm_params_subkinds metadata) = true ->
    forallb value_in_range vs = true ->
    bind_params params vs vars = Some handler_vars ->
    ∃ valuation' : env, starts good' target statics handler_vars valuation'.

(* ======================================================================== *)
(* The way up                                                               *)
(* ======================================================================== *)

(* How a run ends, if it ends: by an exit, with the world that it
   leaves, or by going wrong. *)
Inductive ending : Type :=
  | Leaves (w : exit_world)
  | Fails.

Definition ends (s : state) (o : ending) : Prop :=
  match o with
  | Leaves w => exits_world s w
  | Fails => behaves s Goes_wrong
  end.

(* What the rebuilt term does where the term leaves: for the variables
   at the start of the run and the world of the exit, the ways in which
   the rebuilt term may then end. *)
Definition answers : Type := env -> exit_world -> ending -> Prop.

(* The rebuilt term leaves as the term does: the same world. *)
Definition answers_same : answers :=
  fun (_ : env) (w : exit_world) (o : ending) => o = Leaves w.

(* [after], but for the exits by [k], where the rebuilt term leaves as
   the term does. *)
Definition answers_same_at (k : continuation) (after : answers) : answers :=
  fun (vars : env) (w : exit_world) (o : ending) =>
    if Pos.eqb (exit_cont w) k then o = Leaves w else after vars w o.

(* [e'] is a right rebuilding of [e] under [tenv], where the
   continuations that [e] does not bind have become what [after] says.
   Run alone from a start under [tenv] whose static code is closed and
   that is in range: [e'] ends only as [after] says of an exit of [e],
   unless [e] goes wrong; and where [e] exits, and [after] gives that
   exit an answer and does not let the rebuilt term fail there, [e']
   ends.

   It is not asked that [e'] ends where [after] lets it fail, or gives
   no answer. THE INTENDED READING OF [after], WHICH NO DEFINITION
   ENFORCES: a caller takes for [after] what the term around does
   after an exit, so that [after] lets the rebuilt term fail at an
   exit only where the term around goes wrong after that exit, and
   gives no answer where the term around does not end. An arbitrary
   [after] may permit [Fails] at an exit that is otherwise valid: the
   judgement holds of any [after], and says only that [e'] ends as
   [after] permits. That costs nothing at the top: at [answers_same],
   which gives every exit one answer, an exit, the judgement is a
   refinement ([rebuilt_same_refines_statement]). *)
Definition rebuilt_under (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (after : answers) (e e' : expr) : Prop :=
  ∀ (vars : env) (statics : static_env) (hp : heap) (rd : read_record)
    (valuation : env),
    starts good tenv statics vars valuation ->
    static_code_closed statics ->
    start_in_range e vars statics hp ->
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

(* ======================================================================== *)
(* At [answers_same]: a refinement                                          *)
(* ======================================================================== *)

(* Refinement from every continuation environment, from the starts
   under [tenv] whose static code is closed and that are in range. *)
Definition expr_refines_from
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (source target : expr) : Prop :=
  ∀ (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record) (valuation : env),
    starts good tenv statics vars valuation ->
    static_code_closed statics ->
    start_in_range source vars statics hp ->
    refines (State source vars conts statics hp rd)
      (State target vars conts statics hp rd).

(* With the property that every valuation has, it is
   [FlambdaTypingEnvRefinementSpec.expr_refines_under] from the states
   whose static code is closed and that are in range. *)
Definition expr_refines_from_always_statement : Prop :=
  ∀ (tenv : Typing_env.t) (source target : expr),
    expr_refines_from good_always tenv source target
    <-> ∀ (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
          (rd : read_record),
          env_satisfies_strictly tenv statics vars ->
          static_code_closed statics ->
          start_in_range source vars statics hp ->
          refines (State source vars conts statics hp rd)
            (State target vars conts statics hp rd).

(* Two terms whose code is closed, the second a rebuilding of the first
   that leaves as it does: the second refines the first from every
   continuation environment. *)
Definition rebuilt_same_refines_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (e e' : expr),
    code_closed e = true ->
    code_closed e' = true ->
    rebuilt_under good tenv answers_same e e' ->
    expr_refines_from good tenv e e'.

(* From the environment that knows nothing it is the refinement of two
   units that import the same symbols, each run on its own, if the
   start of a unit is good and the numbers of the source unit are in
   range: the static environment of the imports binds no code, and
   what it binds the symbols to is in range. With the property that
   every valuation has, the start is good. *)
Definition refines_from_unit_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop)
    (imports : list (symbol * import_class)) (source target : expr)
    (valuation : env),
    starts good Typing_env.create (imports_statics imports) [] valuation ->
    numbers_in_range source = true ->
    expr_refines_from good Typing_env.create source target ->
    unit_refines imports source target.

Definition refines_from_always_unit_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (source target : expr),
    numbers_in_range source = true ->
    expr_refines_from good_always Typing_env.create source target ->
    unit_refines imports source target.

(* ======================================================================== *)
(* An [Apply_cont]                                                          *)
(* ======================================================================== *)

(* An [Apply_cont] leaves by its continuation only, and that exit is
   its own use: the environment where it is, and its arguments. *)
Definition apply_cont_exits_shown_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (ac : apply_cont) (metadata : handler_metadata),
    exits_shown good tenv (Apply_cont ac) (ac_continuation ac) metadata
      [(tenv, ac_args ac)].

Definition apply_cont_exits_shown_other_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (ac : apply_cont) (k : continuation) (metadata : handler_metadata),
    k <> ac_continuation ac ->
    exits_shown good tenv (Apply_cont ac) k metadata [].

(* An [Apply_cont] leaves by its continuation with the values of its
   arguments, under the static environment that it started with: so
   what its application admits
   (FlambdaSimplifyPassSpec.application_admits), each exit of it
   admits, where nothing is asked of the valuation of the handler. *)
Definition apply_cont_exits_admit_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (ac : apply_cont) (params : list variable) (metadata : handler_metadata)
    (target : Typing_env.t),
    application_admits params metadata tenv (ac_args ac) target ->
    exits_admit good good_always tenv (Apply_cont ac) (ac_continuation ac)
      params metadata target.

(* An [Apply_cont] whose arguments have values leaves at once, with
   those values and the static environment, heap and record that it
   started with. So any term is a rebuilding of it that, run alone from
   there, ends as [after] says of that exit. *)
Definition apply_cont_rebuilt_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (ac : apply_cont) (e' : expr),
    (∀ (vars : env) (statics : static_env) (hp : heap) (rd : read_record)
       (valuation : env) (vs : list value),
      starts good tenv statics vars valuation ->
      static_code_closed statics ->
      eval_simples vars (ac_args ac) = Some vs ->
      (∀ w' : exit_world,
        after vars (Exit_world (ac_continuation ac) vs statics hp rd)
          (Leaves w') ->
        exits_world (alone e' vars statics hp rd) w')
      ∧ (∀ o : ending,
          ends (alone e' vars statics hp rd) o ->
          after vars (Exit_world (ac_continuation ac) vs statics hp rd) o))
    ->
    rebuilt_under good tenv after (Apply_cont ac) e'.

(* The case where it stays: [after] says of the exits by its
   continuation that the rebuilt term leaves as the term does. *)
Definition apply_cont_rebuilt_same_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (ac : apply_cont),
    (∀ (vars : env) (w : exit_world) (o : ending),
      exit_cont w = ac_continuation ac -> after vars w o <-> o = Leaves w) ->
    rebuilt_under good tenv after (Apply_cont ac) (Apply_cont ac).

(* ======================================================================== *)
(* A non-recursive [Let_cont] whose handler keeps its parameters            *)
(* ======================================================================== *)

(* [after] answers an exit by another continuation with an exit by [k]
   only where it gives that exit every answer: elsewhere the
   [Let_cont] of [k] would catch what is not for it. (In the intended
   reading of [after], it gives an exit every answer where the term
   around goes wrong after it.) *)
Definition answers_avoid (k : continuation) (after : answers) : Prop :=
  ∀ (vars : env) (w w' : exit_world),
    exit_cont w <> k ->
    after vars w (Leaves w') ->
    exit_cont w' = k ->
    ∀ o : ending, after vars w o.

(* [after] says the same at the variables of a handler with these
   parameters as at the variables where the handler is defined. *)
Definition answers_stable (params : list variable) (after : answers)
    : Prop :=
  ∀ (vars handler_vars : env) (vs : list value),
    bind_params params vs vars = Some handler_vars ->
    ∀ (w : exit_world) (o : ending),
      after handler_vars w o <-> after vars w o.

(* The answers that leave as the term does have the two properties,
   and [answers_same_at] keeps them. *)
Definition answers_same_avoid_statement : Prop :=
  ∀ k : continuation, answers_avoid k answers_same.

Definition answers_same_stable_statement : Prop :=
  ∀ params : list variable, answers_stable params answers_same.

Definition answers_same_at_avoid_statement : Prop :=
  ∀ (k k0 : continuation) (after : answers),
    answers_avoid k after -> answers_avoid k (answers_same_at k0 after).

Definition answers_same_at_stable_statement : Prop :=
  ∀ (params : list variable) (k : continuation) (after : answers),
    answers_stable params after ->
    answers_stable params (answers_same_at k after).

(* The way up. The body is rebuilt with the exits by [k] left as they
   are, and the handler under an environment that every exit of the
   body by [k] admits, with a property of its own for its valuation:
   the [Let_cont] of the two is a rebuilding of the [Let_cont]. The
   code of the two bodies is closed. *)
Definition let_cont_rebuilt_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv target : Typing_env.t) (after : answers) (k : continuation)
    (params : list variable) (metadata : handler_metadata)
    (handler handler' body body' : expr),
    code_closed body = true ->
    code_closed body' = true ->
    answers_avoid k after ->
    answers_stable params after ->
    exits_admit good good' tenv body k params metadata target ->
    rebuilt_under good tenv (answers_same_at k after) body body' ->
    rebuilt_under good' target after handler handler' ->
    rebuilt_under good tenv after
      (Let_cont_non_recursive k (Handler params metadata handler) body)
      (Let_cont_non_recursive k (Handler params metadata handler') body').

(* The way down. The exits of the [Let_cont] by a continuation are
   those of the body and those of the handler, which starts where the
   body leaves by [k]. (By [k] itself they are those of the handler
   only; the list says more than it need.) One property is kept all
   the way: at [within] it is the exits seen from an outer place. *)
Definition let_cont_exits_shown_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv target : Typing_env.t) (k k0 : continuation)
    (params : list variable) (metadata metadata0 : handler_metadata)
    (handler body : expr)
    (uses_body uses_handler : list (Typing_env.t * list simple)),
    code_closed body = true ->
    exits_admit good good tenv body k params metadata target ->
    exits_shown good tenv body k0 metadata0 uses_body ->
    exits_shown good target handler k0 metadata0 uses_handler ->
    exits_shown good tenv
      (Let_cont_non_recursive k (Handler params metadata handler) body) k0
      metadata0 (uses_body ++ uses_handler).

(* ======================================================================== *)
(* A term that goes wrong                                                   *)
(* ======================================================================== *)

(* The term goes wrong from every start under [tenv]. *)
Definition goes_wrong_from (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (e : expr) : Prop :=
  ∀ (vars : env) (statics : static_env) (hp : heap) (rd : read_record)
    (valuation : env),
    starts good tenv statics vars valuation ->
    static_code_closed statics ->
    start_in_range e vars statics hp ->
    behaves (alone e vars statics hp rd) Goes_wrong.

(* Any term is a rebuilding of such a term, and it has no exit to
   show. *)
Definition wrong_rebuilt_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (e e' : expr),
    goes_wrong_from good tenv e -> rebuilt_under good tenv after e e'.

Definition wrong_exits_shown_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (e : expr) (k : continuation) (metadata : handler_metadata),
    goes_wrong_from good tenv e -> exits_shown good tenv e k metadata [].

(* [Invalid] is such a term, under every environment. *)
Definition invalid_wrong_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t),
    goes_wrong_from good tenv Invalid.

(* ======================================================================== *)
(* A [Let]                                                                  *)
(* ======================================================================== *)

(* The environment follows a [Let]: from a start under [tenv], where
   the defining expression has run in range ([named_run_in_range]) to
   a value of the kind that the [Let] gives its variable, a run starts
   under [tenv'] with the variable bound to that value and a valuation
   that is [good']. (The machine has no step at a [Let] whose value is
   of another kind.) *)
Definition let_starts (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x : variable) (kind : flambda_kind) (d : named)
    (tenv' : Typing_env.t) : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
    (vars valuation : env) (v : value),
    starts good tenv statics vars valuation ->
    named_run_in_range vars statics hp v hp' ->
    exec_named statics hp rd vars d = Some (v, hp', rd') ->
    kind_of_value v = kind ->
    ∃ valuation' : env,
      starts good' tenv' statics ((x, v) :: vars) valuation'.

(* The defining expression [d'] does as [d] does: from a start under
   [tenv], where [d] has run in range to a value of the kind, [d'] runs
   to the same value, heap and record. Nothing is asked where [d] has
   no value, or one of another kind: the [Let] of [d] goes wrong
   there. *)
Definition named_as (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (kind : flambda_kind) (d d' : named) : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
    (vars valuation : env) (v : value),
    starts good tenv statics vars valuation ->
    named_run_in_range vars statics hp v hp' ->
    exec_named statics hp rd vars d = Some (v, hp', rd') ->
    kind_of_value v = kind ->
    exec_named statics hp rd vars d' = Some (v, hp', rd').

Definition named_as_same_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (kind : flambda_kind) (d : named),
    named_as good tenv kind d d.

(* A [Simple] and the canonical element that the environment answers
   for it (let_simple_canonical_statement of that file). *)
Definition named_as_canonical_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (kind : flambda_kind) (s canonical : simple),
    canonical_in_terms tenv s canonical ->
    named_as good tenv kind (Simple s) (Simple canonical).

(* The way up, the [Let] kept. Its defining expression becomes one
   that does as it does, and its body is rebuilt under the environment
   that follows the [Let]. [after] says the same with the variable
   bound ([answers_stable], of the one variable). *)
Definition let_rebuilt_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv tenv' : Typing_env.t) (after : answers) (x : variable)
    (kind : flambda_kind) (d d' : named) (body body' : expr),
    named_as good tenv kind d d' ->
    let_starts good good' tenv x kind d tenv' ->
    answers_stable [x] after ->
    rebuilt_under good' tenv' after body body' ->
    rebuilt_under good tenv after (Let x kind d body) (Let x kind d' body').

(* The way up, the [Let] removed: the rebuilt body does not use the
   variable, and the defining expression changes no heap. That is
   asked of [d'], what the defining expression has become; [d'] may
   be [d] ([named_as_same]). THE CONDITION IS THE MODEL'S
   ([named_changes_heap]). Simplify's own test before it removes a
   [Let] is another one ([at_most_generative_effects] and a test of
   regions, in simplify/simplify_let_expr.ml, lines 160 to 205; that
   file was not read to write this: the account was given to the
   writer of the rules), and the two are not compared here. It is a
   rebuilding only: the defining expression may have no value. *)
Definition let_rebuilt_unused_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv tenv' : Typing_env.t) (after : answers) (x : variable)
    (kind : flambda_kind) (d d' : named) (body body' : expr),
    named_as good tenv kind d d' ->
    named_changes_heap d' = false ->
    ~ var_free_in_expr x body' ->
    let_starts good good' tenv x kind d tenv' ->
    answers_stable [x] after ->
    rebuilt_under good' tenv' after body body' ->
    rebuilt_under good tenv after (Let x kind d body) body'.

(* The way down. The exits of a [Let] are those of its body, which
   starts under the environment that follows the [Let]. One property
   is kept all the way. *)
Definition let_exits_shown_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv tenv' : Typing_env.t) (x : variable) (kind : flambda_kind)
    (d : named) (body : expr) (k : continuation) (metadata : handler_metadata)
    (uses : list (Typing_env.t * list simple)),
    let_starts good good tenv x kind d tenv' ->
    exits_shown good tenv' body k metadata uses ->
    exits_shown good tenv (Let x kind d body) k metadata uses.

(* A [Let] whose defining expression has, from no start under [tenv],
   a value of the kind goes wrong from every start. *)
Definition let_wrong_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (x : variable) (kind : flambda_kind) (d : named) (body : expr),
    (∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
       (vars valuation : env) (v : value),
      starts good tenv statics vars valuation ->
      named_run_in_range vars statics hp v hp' ->
      exec_named statics hp rd vars d = Some (v, hp', rd') ->
      kind_of_value v <> kind) ->
    goes_wrong_from good tenv (Let x kind d body).

(* ======================================================================== *)
(* The three ways in which the environment follows a [Let]                  *)
(* ======================================================================== *)

(* The three statements of FlambdaTypingEnvRefinementSpec.v about a
   [Let], with the valuation said: it is the valuation of the start
   with the variable bound to the value. So what is asked of the two
   properties is that the second follows the [Let]: it holds of that
   valuation, where the start had the first and the defining
   expression has run to the value. The run may be what gives the
   second: the run of [Get_tag] is, below. *)
Definition good_follows
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x : variable) (kind : flambda_kind) (d : named)
    (tenv' : Typing_env.t) : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
    (vars valuation : env) (v : value),
    starts good tenv statics vars valuation ->
    named_run_in_range vars statics hp v hp' ->
    exec_named statics hp rd vars d = Some (v, hp', rd') ->
    kind_of_value v = kind ->
    good' tenv' statics ((x, v) :: valuation).

(* The property that every valuation has follows every [Let]. *)
Definition good_always_follows_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (x : variable) (kind : flambda_kind) (d : named) (tenv' : Typing_env.t),
    good_follows good good_always tenv x kind d tenv'.

(* What an outer place knew follows ([within]), if the outer
   environment does not bind the variable. *)
Definition within_follows_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (outer : Typing_env.t) (vars_outer : env) (tenv : Typing_env.t)
    (x : variable) (kind : flambda_kind) (d : named) (tenv' : Typing_env.t),
    typing_env_well_formed outer = true ->
    Typing_env.mem None outer (Name_var x) = false ->
    good_follows good good' tenv x kind d tenv' ->
    good_follows (within good outer vars_outer) (within good' outer vars_outer)
      tenv x kind d tenv'.

(* The variable is defined at the kind that the [Let] gives
   (let_declared_refines_under_statement, which covers
   let_refines_under_statement here: the value is of that kind). *)
Definition let_starts_declared_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x : variable) (kind : flambda_kind) (d : named),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var x) = false ->
    good_follows good good' tenv x kind d
      (Typing_env.add_variable_definition tenv x kind Name_mode.normal) ->
    let_starts good good' tenv x kind d
      (Typing_env.add_variable_definition tenv x kind Name_mode.normal).

(* The variable is defined with a type that every value that the
   defining expression gives has, at the kind of the type
   (let_typed_refines_under_statement). The type speaks of variables
   in scope where the [Let] is. *)
Definition let_starts_typed_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x : variable) (kind : flambda_kind) (d : named)
    (ty : flambda_type),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var x) = false ->
    (∀ y : variable, y ∈ free_variables ty -> in_scope_in_terms tenv y) ->
    (∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
       (vars valuation : env) (v : value),
      starts good tenv statics vars valuation ->
      named_run_in_range vars statics hp v hp' ->
      exec_named statics hp rd vars d = Some (v, hp', rd') ->
      kind_of_value v = kind ->
      type_satisfied statics vars v ty) ->
    good_follows good good' tenv x kind d
      (Typing_env.replace_equation
         (Typing_env.add_variable_definition tenv x
            (FlambdaTypeGrammar.kind ty) Name_mode.normal)
         (Name_var x) ty) ->
    let_starts good good' tenv x kind d
      (Typing_env.replace_equation
         (Typing_env.add_variable_definition tenv x
            (FlambdaTypeGrammar.kind ty) Name_mode.normal)
         (Name_var x) ty).

(* Bound to a [Simple], the variable is made equal to it: it is
   defined at the kind at which the environment has the [Simple], and
   the aliases record that the two are equal
   (let_simple_refines_under_statement). *)
Definition let_starts_simple_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (s : simple) (kind : flambda_kind) (result : Typing_env.add_alias_result),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var x) = false ->
    (∀ y : variable, s = Var y -> in_scope_in_terms tenv y) ->
    simple_of_kind tenv s kind ->
    Typing_env.add_alias
      (Typing_env.add_variable_definition tenv x kind Name_mode.normal)
      (Var x) s
    = Some (Ok result) ->
    good_follows good good' tenv x declared (Simple s)
      (Typing_env.add_alias_result_t result) ->
    let_starts good good' tenv x declared (Simple s)
      (Typing_env.add_alias_result_t result).

(* ======================================================================== *)
(* A [Switch]                                                               *)
(* ======================================================================== *)

(* The [Simple] [s'] has the value of [s] from every start under
   [tenv]. *)
Definition simple_as (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (s s' : simple) : Prop :=
  ∀ (statics : static_env) (vars valuation : env),
    starts good tenv statics vars valuation ->
    eval_simple vars s' = eval_simple vars s.

Definition simple_as_same_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (s : simple),
    simple_as good tenv s s.

(* A [Simple] and the canonical element that the environment answers
   for it. *)
Definition simple_as_canonical_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (s canonical : simple),
    canonical_in_terms tenv s canonical -> simple_as good tenv s canonical.

(* The environment follows a [Switch] into its arm of discriminant
   [d]: from a start under [tenv] where the scrutinee has the value
   [d], a run starts under [tenv'], with the same variables and a
   valuation that is [good']. (Simplify's environment of an arm is what
   the meet of the type of the scrutinee with the discriminant
   answers; nothing here names it.) *)
Definition arm_starts (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (scrutinee : simple) (d : Z) (tenv' : Typing_env.t)
    : Prop :=
  ∀ (statics : static_env) (vars valuation : env),
    starts good tenv statics vars valuation ->
    eval_simple vars scrutinee = Some (Value_const (Naked_immediate d)) ->
    ∃ valuation' : env, starts good' tenv' statics vars valuation'.

(* The arm of discriminant [d] is not taken: from no start under
   [tenv] has the scrutinee the value [d]. (Where the meet of the
   type of the scrutinee with the discriminant answers bottom,
   Simplify removes the arm: simplify/simplify_switch_expr.ml, lines
   1047 to 1055; that file was not read to write this: the account
   was given to the writer of the rules. That is ONE DIRECTION ONLY:
   nothing here says that Simplify removes every arm that is not
   taken.) *)
Definition arm_not_taken (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (scrutinee : simple) (d : Z) : Prop :=
  ∀ (statics : static_env) (vars valuation : env),
    starts good tenv statics vars valuation ->
    eval_simple vars scrutinee <> Some (Value_const (Naked_immediate d)).

(* The two may be shown of a [Simple] that has the value of the
   scrutinee: its canonical element, for one. *)
Definition arm_starts_as_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (s s' : simple) (d : Z) (tenv' : Typing_env.t),
    simple_as good tenv s s' ->
    arm_starts good good' tenv s' d tenv' ->
    arm_starts good good' tenv s d tenv'.

Definition arm_not_taken_as_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (s s' : simple) (d : Z),
    simple_as good tenv s s' ->
    arm_not_taken good tenv s' d ->
    arm_not_taken good tenv s d.

(* The way down. An exit of a [Switch] is the exit of the arm taken.
   So each arm that the [Switch] finds for a discriminant is not
   taken, or its exits by [k] are shown, under an environment that
   follows the [Switch] into it, by uses that are all in the list.
   (The uses are asked to be in the list, in any order.) *)
Definition switch_exits_shown_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (scrutinee : simple) (arms : list (Z * apply_cont)) (k : continuation)
    (metadata : handler_metadata) (uses : list (Typing_env.t * list simple)),
    (∀ (d : Z) (ac : apply_cont),
      find_arm d arms = Some ac ->
      arm_not_taken good tenv scrutinee d
      ∨ ∃ (tenv' : Typing_env.t) (uses' : list (Typing_env.t * list simple)),
          arm_starts good good tenv scrutinee d tenv'
          ∧ exits_shown good tenv' (Apply_cont ac) k metadata uses'
          ∧ (∀ use : Typing_env.t * list simple, use ∈ uses' -> use ∈ uses))
    ->
    exits_shown good tenv (Switch scrutinee arms) k metadata uses.

(* What a [Switch] with these arms is where its scrutinee has the
   value [d]: the arm that it finds, or [Invalid] where it finds
   none. *)
Definition arm_expr (d : Z) (arms : list (Z * apply_cont)) : expr :=
  match find_arm d arms with
  | Some ac => Apply_cont ac
  | None => Invalid
  end.

(* The way up, the [Switch] kept. Its scrutinee becomes a [Simple]
   that has its value. Each arm that the [Switch] finds for a
   discriminant is not taken, or is rebuilt, under an environment that
   follows the [Switch] into it, to what the rebuilt [Switch] is at
   that discriminant: its arm, or [Invalid] if the arm has gone. *)
Definition switch_rebuilt_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (scrutinee scrutinee' : simple)
    (arms arms' : list (Z * apply_cont)),
    simple_as good tenv scrutinee scrutinee' ->
    (∀ (d : Z) (ac : apply_cont),
      find_arm d arms = Some ac ->
      arm_not_taken good tenv scrutinee d
      ∨ ∃ (good' : Typing_env.t -> static_env -> env -> Prop)
          (tenv' : Typing_env.t),
          arm_starts good good' tenv scrutinee d tenv'
          ∧ rebuilt_under good' tenv' after (Apply_cont ac) (arm_expr d arms'))
    ->
    rebuilt_under good tenv after (Switch scrutinee arms)
      (Switch scrutinee' arms').

(* No arm is left: a [Switch] none of whose arms is taken goes wrong
   from every start ([wrong_rebuilt], [wrong_exits_shown]). *)
Definition switch_wrong_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (scrutinee : simple) (arms : list (Z * apply_cont)),
    (∀ (d : Z) (ac : apply_cont),
      find_arm d arms = Some ac -> arm_not_taken good tenv scrutinee d) ->
    goes_wrong_from good tenv (Switch scrutinee arms).

(* The way up, the [Switch] become one term: a rebuilding of every arm
   that is taken, each under an environment that follows the [Switch]
   into it. (One arm is left, or the arms that are left do the
   same.) *)
Definition switch_rebuilt_one_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (scrutinee : simple) (arms : list (Z * apply_cont))
    (e' : expr),
    (∀ (d : Z) (ac : apply_cont),
      find_arm d arms = Some ac ->
      arm_not_taken good tenv scrutinee d
      ∨ ∃ (good' : Typing_env.t -> static_env -> env -> Prop)
          (tenv' : Typing_env.t),
          arm_starts good good' tenv scrutinee d tenv'
          ∧ rebuilt_under good' tenv' after (Apply_cont ac) e') ->
    rebuilt_under good tenv after (Switch scrutinee arms) e'.

(* A [Switch] whose scrutinee is known to be a constant is its arm for
   that constant, the way up and the way down
   (FlambdaTypingEnvRefinementSpec.switch_known_statement, which has
   the premise of [simple_as_canonical]). *)
Definition switch_known_rebuilt_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (scrutinee : simple) (i : Z)
    (arms : list (Z * apply_cont)) (ac : apply_cont) (e' : expr),
    simple_as good tenv scrutinee (Const (Naked_immediate i)) ->
    find_arm i arms = Some ac ->
    rebuilt_under good tenv after (Apply_cont ac) e' ->
    rebuilt_under good tenv after (Switch scrutinee arms) e'.

Definition switch_known_exits_shown_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (scrutinee : simple) (i : Z) (arms : list (Z * apply_cont))
    (ac : apply_cont) (k : continuation) (metadata : handler_metadata)
    (uses : list (Typing_env.t * list simple)),
    simple_as good tenv scrutinee (Const (Naked_immediate i)) ->
    find_arm i arms = Some ac ->
    exits_shown good tenv (Apply_cont ac) k metadata uses ->
    exits_shown good tenv (Switch scrutinee arms) k metadata uses.

(* An arm of another discriminant than that constant is not taken. *)
Definition arm_not_taken_known_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (scrutinee : simple) (i d : Z),
    simple_as good tenv scrutinee (Const (Naked_immediate i)) ->
    d <> i ->
    arm_not_taken good tenv scrutinee d.

(* Two environments of an arm. The environment as it was, ... *)
Definition arm_starts_same_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (scrutinee : simple) (d : Z),
    arm_starts good good tenv scrutinee d tenv.

(* ... and with a [Simple] that has the value of the scrutinee made
   equal to the discriminant: its variable may occur in terms, and
   the property is kept (FlambdaSimplifyPassSpec.arm_env, where the
   [Simple] is the canonical element of the scrutinee). *)
Definition arm_starts_alias_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (scrutinee s : simple) (d : Z)
    (result : Typing_env.add_alias_result),
    simple_as good tenv scrutinee s ->
    (∀ x : variable, s = Var x -> in_scope_in_terms tenv x) ->
    Typing_env.add_alias tenv s (Const (Naked_immediate d))
    = Some (Ok result) ->
    (∀ (statics : static_env) (valuation : env),
      good tenv statics valuation ->
      good' (Typing_env.add_alias_result_t result) statics valuation) ->
    arm_starts good good' tenv scrutinee d
      (Typing_env.add_alias_result_t result).

(* ======================================================================== *)
(* A non-recursive [Let_cont] whose handler loses parameters                *)
(* ======================================================================== *)

(* The world of an exit with the values that the mask keeps
   (FlambdaUnusedParamsSpec.keep_all_or). *)
Definition world_kept (mask : option (list bool)) (w : exit_world)
    : exit_world :=
  Exit_world (exit_cont w) (keep_all_or mask (exit_values w)) (exit_statics w)
    (exit_heap w) (exit_reads w).

(* What [after] says, of an exit by [k], of that exit with the values
   that the mask keeps; and what it says of the other exits. So where
   [after] is [answers_same_at k], the rebuilt term leaves by [k] with
   the values kept; and where [after] says something else of the
   exits by [k], it is said of the values kept. *)
Definition answers_dropping (k : continuation) (mask : option (list bool))
    (after : answers) : answers :=
  fun (vars : env) (w : exit_world) (o : ending) =>
    if Pos.eqb (exit_cont w) k
    then after vars (world_kept mask w) o
    else after vars w o.

(* With no mask it is [after]. *)
Definition answers_dropping_none_statement : Prop :=
  ∀ (k : continuation) (after : answers) (vars : env) (w : exit_world)
    (o : ending),
    answers_dropping k None after vars w o <-> after vars w o.

(* It keeps the two properties of the answers. *)
Definition answers_dropping_avoid_statement : Prop :=
  ∀ (k k0 : continuation) (mask : option (list bool)) (after : answers),
    answers_avoid k after -> answers_avoid k (answers_dropping k0 mask after).

Definition answers_dropping_stable_statement : Prop :=
  ∀ (params : list variable) (k : continuation) (mask : option (list bool))
    (after : answers),
    answers_stable params after ->
    answers_stable params (answers_dropping k mask after).

(* An application of [k]: a rebuilding of the application with the
   arguments that the mask keeps is a rebuilding of the application,
   where the answers are those for the values kept. (The application
   with the arguments kept is FlambdaUnusedParamsSpec.drop_args, with
   the mask that a list has for [k]. It is a rebuilding of itself
   where [after] is [answers_same_at k]: [apply_cont_rebuilt_same].) *)
Definition apply_cont_dropping_rebuilt_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (ac : apply_cont) (mask : option (list bool))
    (e' : expr),
    rebuilt_under good tenv after
      (Apply_cont
         (Apply_cont_expr (ac_continuation ac)
            (keep_all_or mask (ac_args ac)) (ac_trap_action ac)))
      e' ->
    rebuilt_under good tenv (answers_dropping (ac_continuation ac) mask after)
      (Apply_cont ac) e'.

(* The way up. As [let_cont_rebuilt], but the rebuilt handler has the
   parameters that the mask keeps, and their kinds: the mask fits the
   rebuilt handler, which does not use a parameter that goes
   (FlambdaModelParamsDroppedSpec.mask_fits, [metadata_kept]); and the
   body is rebuilt with the exits by [k] become exits by [k] with the
   values that the mask keeps. The handler is rebuilt under an
   environment that every exit of the body by [k] admits, with all its
   parameters. *)
Definition let_cont_dropping_rebuilt_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv target : Typing_env.t) (after : answers) (k : continuation)
    (params : list variable) (metadata metadata' : handler_metadata)
    (mask : option (list bool)) (handler handler' body body' : expr),
    code_closed body = true ->
    code_closed body' = true ->
    answers_avoid k after ->
    answers_stable params after ->
    mask_fits mask params handler' ->
    metadata_kept mask metadata metadata' ->
    exits_admit good good' tenv body k params metadata target ->
    rebuilt_under good tenv
      (answers_dropping k mask (answers_same_at k after)) body body' ->
    rebuilt_under good' target after handler handler' ->
    rebuilt_under good tenv after
      (Let_cont_non_recursive k (Handler params metadata handler) body)
      (Let_cont_non_recursive k
         (Handler (keep_all_or mask params) metadata' handler') body').

(* ======================================================================== *)
(* A tag is the tag of no immediate                                         *)
(* ======================================================================== *)

(* The valuations in which no name under a [Get_tag] relation of the
   environment holds an immediate
   (FlambdaModelTagsSpec.tags_of_blocks), as a property that a start
   has with another. The claims about the compiler's meet are made of
   such valuations: where a tag is met with numbers, the meet makes
   the name under the relation a block. *)
Definition with_tags (good : Typing_env.t -> static_env -> env -> Prop)
    : Typing_env.t -> static_env -> env -> Prop :=
  fun (tenv : Typing_env.t) (statics : static_env) (valuation : env) =>
    good tenv statics valuation ∧ tags_of_blocks valuation tenv.

(* What it gives. Nothing is said of the tag in the property: where
   the environment has, for a name that has a value, the type that
   says that it is the tag of another name, a valuation that
   satisfies the environment and has the property gives that other
   name a block of that tag, and the tag is a tag
   (FlambdaTypeMeaningSpec.relation_holds: the relation holds of an
   immediate with any number, and of a block with its tag if that is
   in range). *)
Definition tags_blocks_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (n m : name) (mode : Binding_time.With_name_mode.t) (v : value),
    typing_env_satisfied_strictly statics valuation tenv ->
    tags_of_blocks valuation tenv ->
    Keyed.lookup name_eqb n (Typing_env.names_to_types tenv)
    = Some (get_tag_for_block m, mode) ->
    value_of_name valuation n = Some v ->
    ∃ (i : Z) (w : value) (fields : list value),
      v = Value_const (Naked_immediate i)
      ∧ value_of_name valuation m = Some w
      ∧ block_of statics w = Some (i, fields)
      ∧ is_tag i.

(* THE START. The environment that knows nothing has no relation; so
   the refinement of two units follows from the judgement with the
   property. *)
Definition tags_create_statement : Prop :=
  ∀ valuation : env, tags_of_blocks valuation Typing_env.create.

Definition refines_from_tags_unit_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (source target : expr),
    numbers_in_range source = true ->
    expr_refines_from (with_tags good_always) Typing_env.create source target
    -> unit_refines imports source target.

(* THE STEPS OF THE ENVIRONMENT. A variable defined keeps the
   property, whatever value it is bound to: an environment that is
   well formed has it under no relation. *)
Definition tags_defined_statement : Prop :=
  ∀ (valuation : env) (tenv : Typing_env.t) (x : variable)
    (kind : flambda_kind) (mode : Name_mode.t) (v : value),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var x) = false ->
    tags_of_blocks valuation tenv ->
    tags_of_blocks ((x, v) :: valuation)
      (Typing_env.add_variable_definition tenv x kind mode).

(* So do the parameters of a handler, bound to any values. *)
Definition tags_params_statement : Prop :=
  ∀ (valuation valuation' : env) (tenv : Typing_env.t)
    (params : list (variable * flambda_kind)) (vs : list value),
    typing_env_invariant tenv ->
    distinct (map fst params) = true ->
    (∀ x : variable,
      x ∈ map fst params -> Typing_env.mem None tenv (Name_var x) = false) ->
    bind_params (map fst params) vs valuation = Some valuation' ->
    tags_of_blocks valuation tenv ->
    tags_of_blocks valuation'
      (Typing_env.add_definitions_of_params tenv params).

(* A name given a type keeps it, if no name under a [Get_tag] relation
   in that type holds an immediate. *)
Definition tags_typed_statement : Prop :=
  ∀ (valuation : env) (tenv : Typing_env.t) (n : name) (ty : flambda_type),
    tags_of_blocks valuation tenv ->
    type_tags_of_blocks valuation ty ->
    tags_of_blocks valuation (Typing_env.replace_equation tenv n ty).

(* Two [Simple]s made equal keep it: the types of the names stay. *)
Definition tags_aliased_statement : Prop :=
  ∀ (valuation : env) (tenv : Typing_env.t)
    (canonical_element1 canonical_element2 : simple)
    (result : Typing_env.add_alias_result),
    Typing_env.add_alias tenv canonical_element1 canonical_element2
    = Some (Ok result) ->
    tags_of_blocks valuation tenv ->
    tags_of_blocks valuation (Typing_env.add_alias_result_t result).

(* THE RUN OF [Get_tag] GIVES IT. The primitive has a value on no
   immediate: where it has run on a [Simple] whose variable may occur
   in terms, the valuation of the start has no immediate there. *)
Definition get_tag_no_immediate_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
    (vars valuation : env) (s : simple) (v w : value),
    starts good tenv statics vars valuation ->
    (∀ y : variable, s = Var y -> in_scope_in_terms tenv y) ->
    exec_named statics hp rd vars (Prim (Unary Get_tag) [s])
    = Some (v, hp', rd') ->
    eval_simple valuation s = Some w ->
    ~ is_immediate w.

(* THE THREE WAYS OF A [Let]. The property follows the [Let] with the
   other property, where the variable is defined at the kind that the
   [Let] gives, ... *)
Definition tags_follow_declared_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x : variable) (kind : flambda_kind) (d : named),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var x) = false ->
    good_follows good good' tenv x kind d
      (Typing_env.add_variable_definition tenv x kind Name_mode.normal) ->
    good_follows (with_tags good) (with_tags good') tenv x kind d
      (Typing_env.add_variable_definition tenv x kind Name_mode.normal).

(* ... where it is defined with a type, if no name under a [Get_tag]
   relation in the type holds an immediate once the defining
   expression has run, ... *)
Definition tags_follow_typed_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x : variable) (kind : flambda_kind) (d : named)
    (ty : flambda_type),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var x) = false ->
    (∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
       (vars valuation : env) (v : value),
      starts (with_tags good) tenv statics vars valuation ->
      named_run_in_range vars statics hp v hp' ->
      exec_named statics hp rd vars d = Some (v, hp', rd') ->
      kind_of_value v = kind ->
      type_tags_of_blocks ((x, v) :: valuation) ty) ->
    good_follows good good' tenv x kind d
      (Typing_env.replace_equation
         (Typing_env.add_variable_definition tenv x
            (FlambdaTypeGrammar.kind ty) Name_mode.normal)
         (Name_var x) ty) ->
    good_follows (with_tags good) (with_tags good') tenv x kind d
      (Typing_env.replace_equation
         (Typing_env.add_variable_definition tenv x
            (FlambdaTypeGrammar.kind ty) Name_mode.normal)
         (Name_var x) ty).

(* ... and where it is made equal to a [Simple]. *)
Definition tags_follow_simple_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (s : simple) (kind : flambda_kind) (result : Typing_env.add_alias_result),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var x) = false ->
    Typing_env.add_alias
      (Typing_env.add_variable_definition tenv x kind Name_mode.normal)
      (Var x) s
    = Some (Ok result) ->
    good_follows good good' tenv x declared (Simple s)
      (Typing_env.add_alias_result_t result) ->
    good_follows (with_tags good) (with_tags good') tenv x declared
      (Simple s) (Typing_env.add_alias_result_t result).

(* THE [Let] OF [Get_tag] on a name, with the type that says that its
   variable is the tag of the name
   (FlambdaTypeGrammar.get_tag_for_block): the run gives the property
   of the new relation. (That the value has that type, so that the
   environment is satisfied, is
   FlambdaSimplifyPrimitivesSpec.get_tag_relation_type_statement,
   whose premise is that the tag of the block is a tag.) *)
Definition tags_follow_get_tag_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x : variable) (kind : flambda_kind) (n : name),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var x) = false ->
    (∀ y : variable, n = Name_var y -> in_scope_in_terms tenv y) ->
    good_follows good good' tenv x kind
      (Prim (Unary Get_tag) [simple_of_name n])
      (Typing_env.replace_equation
         (Typing_env.add_variable_definition tenv x
            (FlambdaTypeGrammar.kind (get_tag_for_block n)) Name_mode.normal)
         (Name_var x) (get_tag_for_block n)) ->
    good_follows (with_tags good) (with_tags good') tenv x kind
      (Prim (Unary Get_tag) [simple_of_name n])
      (Typing_env.replace_equation
         (Typing_env.add_variable_definition tenv x
            (FlambdaTypeGrammar.kind (get_tag_for_block n)) Name_mode.normal)
         (Name_var x) (get_tag_for_block n)).

(* THE RULE OF THE [Let] OF [Get_tag], whole: the environment with the
   relation follows it, with the property of the tags. ONE PREMISE IS
   SEEN, of the value that the name has at a start: [Get_tag] reads
   no location. A block that has an identity is a location of the
   heap; the run of [Get_tag] has a value on it, and neither the
   relation nor the type of a variant holds of a location. So a match
   on such a block is not covered. (That the tag of the block is a
   tag, the premise of
   FlambdaSimplifyPrimitivesSpec.get_tag_relation_type_statement, is
   had from the start in range: [block_tag_in_range_statement].) *)
Definition let_starts_get_tag_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x : variable) (kind : flambda_kind) (n : name),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var x) = false ->
    (∀ y : variable, n = Name_var y -> in_scope_in_terms tenv y) ->
    (∀ (statics : static_env) (vars valuation : env) (w : value)
       (l : location),
      starts (with_tags good) tenv statics vars valuation ->
      value_of_name vars n = Some w ->
      w <> Value_location l) ->
    good_follows good good' tenv x kind
      (Prim (Unary Get_tag) [simple_of_name n])
      (Typing_env.replace_equation
         (Typing_env.add_variable_definition tenv x
            (FlambdaTypeGrammar.kind (get_tag_for_block n)) Name_mode.normal)
         (Name_var x) (get_tag_for_block n)) ->
    let_starts (with_tags good) (with_tags good') tenv x kind
      (Prim (Unary Get_tag) [simple_of_name n])
      (Typing_env.replace_equation
         (Typing_env.add_variable_definition tenv x
            (FlambdaTypeGrammar.kind (get_tag_for_block n)) Name_mode.normal)
         (Name_var x) (get_tag_for_block n)).

(* ======================================================================== *)
(* A start read, and a start under an environment that is not named         *)
(* ======================================================================== *)

(* WHAT A START IS, stated, so that no proof need unfold [starts]. *)
Definition starts_parts_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (statics : static_env) (vars valuation : env),
    starts good tenv statics vars valuation
    <-> bound_in_terms tenv vars
        ∧ typing_env_satisfied_strictly statics valuation tenv
        ∧ agrees_in_terms tenv valuation vars
        ∧ good tenv statics valuation.

(* At a start the machine satisfies the environment strictly. *)
Definition starts_satisfies_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (statics : static_env) (vars valuation : env),
    starts good tenv statics vars valuation ->
    env_satisfies_strictly tenv statics vars.

(* So are the two properties of valuations of this file. *)
Definition within_parts_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (outer : Typing_env.t)
    (vars_outer : env) (tenv : Typing_env.t) (statics : static_env)
    (valuation : env),
    within good outer vars_outer tenv statics valuation
    <-> good tenv statics valuation
        ∧ typing_env_satisfied_strictly statics valuation outer
        ∧ agrees_in_terms outer valuation vars_outer.

Definition with_tags_parts_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (statics : static_env) (valuation : env),
    with_tags good tenv statics valuation
    <-> good tenv statics valuation ∧ tags_of_blocks valuation tenv.

(* A variable that may occur in terms has a value at a start, the same
   in the machine and in the valuation. *)
Definition starts_value_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (statics : static_env) (vars valuation : env) (x : variable),
    starts good tenv statics vars valuation ->
    in_scope_in_terms tenv x ->
    ∃ v : value, lookup x vars = Some v ∧ lookup x valuation = Some v.

(* A start with a property is one with a property that follows from
   it there. *)
Definition starts_weaker_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (statics : static_env) (vars valuation : env),
    (good tenv statics valuation -> good' tenv statics valuation) ->
    starts good tenv statics vars valuation ->
    starts good' tenv statics vars valuation.

(* A variable is defined and the machine binds it to a value of the
   kind: a run starts with the valuation that binds the variable to
   that value. (The first step of [let_starts_declared_statement],
   with the valuation said.) *)
Definition starts_defined_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (statics : static_env) (vars valuation : env)
    (x : variable) (kind : flambda_kind) (v : value),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var x) = false ->
    kind_of_value v = kind ->
    starts good tenv statics vars valuation ->
    good' (Typing_env.add_variable_definition tenv x kind Name_mode.normal)
      statics ((x, v) :: valuation) ->
    starts good'
      (Typing_env.add_variable_definition tenv x kind Name_mode.normal)
      statics ((x, v) :: vars) ((x, v) :: valuation).

(* THE ENVIRONMENT IS NOT NAMED. The rules above that give a start
   under an environment name it: the model's environment after a
   definition, an equation or an alias. Of the environment that the
   compiler answers for an equation or a meet, what is known may be
   only what the answer means: the same [Simple]s may occur in terms,
   and a valuation that satisfied the environment given has become one
   that satisfies the environment answered strictly and gives the
   variables that the environment given knew the values that they had
   (FlambdaMeetSpec.extended_from). The statements below make a start
   of that; nothing in them names the environment answered. *)

(* The same [Simple]s may occur in terms under two environments: the
   same variables may. *)
Definition terms_kept_in_scope_statement : Prop :=
  ∀ tenv tenv' : Typing_env.t,
    (∀ s : simple,
      Typing_env.mem_simple (Some Name_mode.normal) tenv' s
      = Typing_env.mem_simple (Some Name_mode.normal) tenv s) ->
    ∀ x : variable, in_scope_in_terms tenv' x <-> in_scope_in_terms tenv x.

(* THE SAME VARIABLES OF THE MACHINE, ANOTHER ENVIRONMENT. No variable
   may occur in terms that could not, and the valuation has become one
   that keeps what the first environment knew and satisfies the second
   strictly. *)
Definition starts_extended_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv tenv' : Typing_env.t) (statics : static_env)
    (vars valuation valuation' : env),
    (∀ x : variable, in_scope_in_terms tenv' x -> in_scope_in_terms tenv x) ->
    extended_from tenv valuation valuation' ->
    typing_env_satisfied_strictly statics valuation' tenv' ->
    good' tenv' statics valuation' ->
    starts good tenv statics vars valuation ->
    starts good' tenv' statics vars valuation'.

(* So for an arm of a [Switch]. *)
Definition arm_starts_extended_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (scrutinee : simple) (d : Z) (tenv' : Typing_env.t),
    (∀ x : variable, in_scope_in_terms tenv' x -> in_scope_in_terms tenv x) ->
    (∀ (statics : static_env) (vars valuation : env),
      starts good tenv statics vars valuation ->
      eval_simple vars scrutinee = Some (Value_const (Naked_immediate d)) ->
      ∃ valuation' : env,
        extended_from tenv valuation valuation'
        ∧ typing_env_satisfied_strictly statics valuation' tenv'
        ∧ good' tenv' statics valuation') ->
    arm_starts good good' tenv scrutinee d tenv'.

(* A [Let]. Nothing is asked of the environment after it but this: the
   variables that may occur in terms are those that could and the
   variable of the [Let]; and where the defining expression has run to
   a value of the kind, some valuation gives the variables that could
   occur in terms the values that they had, gives the variable of the
   [Let] that value, satisfies the environment strictly and is
   [good']. *)
Definition let_starts_agreeing_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x : variable) (kind : flambda_kind) (d : named)
    (tenv' : Typing_env.t),
    (∀ y : variable,
      in_scope_in_terms tenv' y -> y = x ∨ in_scope_in_terms tenv y) ->
    (∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
       (vars valuation : env) (v : value),
      starts good tenv statics vars valuation ->
      named_run_in_range vars statics hp v hp' ->
      exec_named statics hp rd vars d = Some (v, hp', rd') ->
      kind_of_value v = kind ->
      ∃ valuation' : env,
        (∀ y : variable,
          in_scope_in_terms tenv y ->
          y <> x -> lookup y valuation' = lookup y valuation)
        ∧ lookup x valuation' = Some v
        ∧ typing_env_satisfied_strictly statics valuation' tenv'
        ∧ good' tenv' statics valuation') ->
    let_starts good good' tenv x kind d tenv'.

(* The same, in the form of an equation added once the variable is
   defined, at any kind: the same [Simple]s may occur in terms as
   after the definition, and the valuation keeps what the environment
   knew after the definition, with the variable bound to the value.
   (That valuation satisfies the environment after the definition if
   the value is of the kind: [starts_defined_statement].) *)
Definition let_starts_extended_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x : variable) (kind kind' : flambda_kind)
    (d : named) (tenv' : Typing_env.t),
    typing_env_well_formed tenv = true ->
    (∀ s : simple,
      Typing_env.mem_simple (Some Name_mode.normal) tenv' s
      = Typing_env.mem_simple (Some Name_mode.normal)
          (Typing_env.add_variable_definition tenv x kind' Name_mode.normal)
          s) ->
    (∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
       (vars valuation : env) (v : value),
      starts good tenv statics vars valuation ->
      named_run_in_range vars statics hp v hp' ->
      exec_named statics hp rd vars d = Some (v, hp', rd') ->
      kind_of_value v = kind ->
      ∃ valuation' : env,
        extended_from
          (Typing_env.add_variable_definition tenv x kind' Name_mode.normal)
          ((x, v) :: valuation) valuation'
        ∧ typing_env_satisfied_strictly statics valuation' tenv'
        ∧ good' tenv' statics valuation') ->
    let_starts good good' tenv x kind d tenv'.

(* ANOTHER DEFINING EXPRESSION. What follows the [Let] of [d'] follows
   the [Let] of a defining expression that does as [d'] does
   ([named_as]): so a rule for a [Simple] is one for a primitive that
   is known to be that [Simple]. *)
Definition let_starts_named_as_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x : variable) (kind : flambda_kind) (d d' : named)
    (tenv' : Typing_env.t),
    named_as good tenv kind d d' ->
    let_starts good good' tenv x kind d' tenv' ->
    let_starts good good' tenv x kind d tenv'.

Definition good_follows_named_as_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x : variable) (kind : flambda_kind) (d d' : named)
    (tenv' : Typing_env.t),
    named_as good tenv kind d d' ->
    good_follows good good' tenv x kind d' tenv' ->
    good_follows good good' tenv x kind d tenv'.

(* WHAT AN OUTER PLACE KNEW ([within]) is kept where a variable is
   bound that the outer environment does not bind, under any
   environment, ... *)
Definition within_defined_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (outer : Typing_env.t) (vars_outer : env) (tenv tenv' : Typing_env.t)
    (statics : static_env) (valuation : env) (x : variable) (v : value),
    typing_env_well_formed outer = true ->
    Typing_env.mem None outer (Name_var x) = false ->
    within good outer vars_outer tenv statics valuation ->
    good' tenv' statics ((x, v) :: valuation) ->
    within good' outer vars_outer tenv' statics ((x, v) :: valuation).

(* ... and where the valuation has become one that keeps what an
   environment knew, IF THAT ENVIRONMENT KNOWS EVERY VARIABLE THAT THE
   OUTER ONE KNOWS, at any name mode. (An environment of which only
   the [Simple]s that may occur in terms are known need not: the outer
   one may know a variable that occurs in types only.) *)
Definition within_extended_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (outer : Typing_env.t) (vars_outer : env) (tenv tenv' : Typing_env.t)
    (statics : static_env) (valuation valuation' : env),
    typing_env_well_formed outer = true ->
    (∀ x : variable,
      Typing_env.mem None outer (Name_var x) = true ->
      Typing_env.mem None tenv (Name_var x) = true) ->
    extended_from tenv valuation valuation' ->
    within good outer vars_outer tenv statics valuation ->
    good' tenv' statics valuation' ->
    within good' outer vars_outer tenv' statics valuation'.

(* ======================================================================== *)
(* A handler that has become one application: its uses go where it goes     *)
(* ======================================================================== *)

(* Where the handler of a non-recursive [Let_cont] is rebuilt to one
   [Apply_cont], Simplify makes an application of its continuation
   the application of the handler, with the arguments put for the
   parameters (FlambdaForwardSpec.forwarded_keeping), and the
   [Let_cont] goes if nothing applies its continuation any more. The
   application [target] below is that of the REBUILT handler: what the
   source handler is does not matter.

   Not covered: a [Let_cont] that stays because a call returns to its
   continuation; a handler that is the handler of an exception; a
   handler found to be the same as that of another continuation. The
   machine does not execute trap actions, so nothing is asked of
   them. *)

(* [after], but for the exits by [k]: there the rebuilt term ends as
   the application [target] does where the parameters are bound to
   the values of the exit. It leaves by the continuation of [target]
   with the values of its arguments, or goes wrong where one has no
   value. *)
Definition answers_forwarded (k : continuation) (params : list variable)
    (target : apply_cont) (after : answers) : answers :=
  fun (vars : env) (w : exit_world) (o : ending) =>
    if Pos.eqb (exit_cont w) k
    then
      match
        eval_simples (combine params (exit_values w) ++ vars) (ac_args target)
      with
      | Some vs =>
        o
        = Leaves
            (Exit_world (ac_continuation target) vs (exit_statics w)
               (exit_heap w) (exit_reads w))
      | None => o = Fails
      end
    else after vars w o.

(* It keeps the two properties of answers: the first for a
   continuation that [target] does not apply, the second for
   parameters that are not among the arguments of [target]. *)
Definition answers_forwarded_avoid_statement : Prop :=
  ∀ (k k0 : continuation) (params : list variable) (target : apply_cont)
    (after : answers),
    answers_avoid k after ->
    ac_continuation target <> k ->
    answers_avoid k (answers_forwarded k0 params target after).

Definition answers_forwarded_stable_statement : Prop :=
  ∀ (bound : list variable) (k : continuation) (params : list variable)
    (target : apply_cont) (after : answers),
    answers_stable bound after ->
    (∀ x : variable, x ∈ bound -> ~ Var x ∈ ac_args target) ->
    answers_stable bound (answers_forwarded k params target after).

(* THE USE. An application of [k] is rebuilt to the application of
   the handler with arguments put for the parameters: any that have
   the values of its own ([simple_as]; they may be its own,
   [simple_as_same_statement]). No other premise: the lengths of the
   two lists and the parameters are not looked at. *)
Definition apply_cont_forwarded_rebuilt_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (k : continuation) (params : list variable)
    (target : apply_cont) (args args' : list simple)
    (action action' : option trap_action),
    Forall2 (simple_as good tenv) args args' ->
    rebuilt_under good tenv (answers_forwarded k params target after)
      (Apply_cont (Apply_cont_expr k args action))
      (Apply_cont (forwarded_keeping action' params args' target)).

(* THE [Let_cont], GONE. The body is rebuilt with its exits by [k]
   forwarded, and the handler is rebuilt to the application, under an
   environment that every exit of the body by [k] admits: the rebuilt
   body is a rebuilding of the [Let_cont]. The parameters are
   distinct, so that binding them one after the other is putting the
   arguments for them. *)
Definition let_cont_forwarded_rebuilt_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv target_env : Typing_env.t) (after : answers) (k : continuation)
    (params : list variable) (metadata : handler_metadata) (handler : expr)
    (target : apply_cont) (body body' : expr),
    code_closed body = true ->
    distinct params = true ->
    answers_stable params after ->
    exits_admit good good' tenv body k params metadata target_env ->
    rebuilt_under good tenv (answers_forwarded k params target after) body
      body' ->
    rebuilt_under good' target_env after handler (Apply_cont target) ->
    rebuilt_under good tenv after
      (Let_cont_non_recursive k (Handler params metadata handler) body) body'.

(* A REBUILT TERM THAT ENDS AS ANOTHER. A rebuilding stays one where
   the rebuilt term is put for another that ends as it does from
   every start of the judgement. *)
Definition rebuilt_target_as_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (e e0' e' : expr),
    (∀ (vars : env) (statics : static_env) (hp : heap) (rd : read_record)
       (valuation : env),
      starts good tenv statics vars valuation ->
      static_code_closed statics ->
      start_in_range e vars statics hp ->
      ∀ o : ending,
        ends (alone e' vars statics hp rd) o
        <-> ends (alone e0' vars statics hp rd) o) ->
    rebuilt_under good tenv after e e0' ->
    rebuilt_under good tenv after e e'.

(* ======================================================================== *)
(* The range of a valuation                                                 *)
(* ======================================================================== *)

(* THE VALUATION GIVES EVERY VARIABLE THAT THE ENVIRONMENT KNOWS A
   VALUE IN RANGE, and the static environment is in range: the
   numbers of every code that it binds, and what every symbol is
   bound to (FlambdaRangeSpec.statics_in_range).
   [start_in_range] and [named_run_in_range] are of the machine. A
   valuation also gives values to the variables that exist only in
   types, of which the machine says nothing
   (FlambdaTypingEnvRangeSpec.v says so of the model's own notion).
   The property is asked where the environment knows a variable, at
   any name mode, and not of the whole valuation: the claim of a meet
   says what the valuation that it answers gives the variables that
   the environment knew (FlambdaMeetSpec.extended_from), and nothing
   of the others. IT IS NOT WHAT THE JOIN OF ENVIRONMENTS ASKS of the
   run at a use (FlambdaJoinInTermsSpec.run_with_values: the static
   environment is valid, every variable that the use knows has a
   value, and the blocks that those variables hold have tags in
   range). It gives the second and the third of those, and asks more
   of numbers: every number of the values, of the code that is bound
   and of what the symbols are bound to, is in range, not the tags of
   blocks only. The
   first, that the static environment is valid
   (FlambdaClosuresSpec.statics_valid), is not in it. *)
Definition known_in_range (tenv : Typing_env.t) (statics : static_env)
    (valuation : env) : Prop :=
  statics_in_range statics
  ∧ ∀ x : variable,
      Typing_env.mem None tenv (Name_var x) = true ->
      ∃ v : value, lookup x valuation = Some v ∧ value_in_range v = true.

(* As a property that a start has with another. *)
Definition with_range (good : Typing_env.t -> static_env -> env -> Prop)
    : Typing_env.t -> static_env -> env -> Prop :=
  fun (tenv : Typing_env.t) (statics : static_env) (valuation : env) =>
    good tenv statics valuation ∧ known_in_range tenv statics valuation.

(* The two, stated so that no proof need unfold them. *)
Definition known_in_range_parts_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (valuation : env),
    known_in_range tenv statics valuation
    <-> statics_in_range statics
        ∧ ∀ x : variable,
            Typing_env.mem None tenv (Name_var x) = true ->
            ∃ v : value,
              lookup x valuation = Some v ∧ value_in_range v = true.

Definition with_range_parts_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (statics : static_env) (valuation : env),
    with_range good tenv statics valuation
    <-> good tenv statics valuation ∧ known_in_range tenv statics valuation.

(* THE START. The environment that knows nothing knows no variable,
   and what the imports of a unit bind the symbols to is in range; so
   the refinement of two units follows from the judgement with the
   property, for any property that the start of the unit has, ... *)
Definition range_create_statement : Prop :=
  ∀ (statics : static_env) (valuation : env),
    statics_in_range statics ->
    known_in_range Typing_env.create statics valuation.

Definition refines_from_range_unit_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop)
    (imports : list (symbol * import_class)) (source target : expr)
    (valuation : env),
    starts good Typing_env.create (imports_statics imports) [] valuation ->
    numbers_in_range source = true ->
    expr_refines_from (with_range good) Typing_env.create source target ->
    unit_refines imports source target.

(* ... and so with the property of the tags. *)
Definition refines_from_range_tags_unit_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (source target : expr),
    numbers_in_range source = true ->
    expr_refines_from (with_range (with_tags good_always)) Typing_env.create
      source target ->
    unit_refines imports source target.

(* THE STEPS OF THE ENVIRONMENT. A variable defined keeps the
   property, if it is bound to a value in range. *)
Definition range_defined_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (valuation : env)
    (x : variable) (kind : flambda_kind) (mode : Name_mode.t) (v : value),
    value_in_range v = true ->
    known_in_range tenv statics valuation ->
    known_in_range (Typing_env.add_variable_definition tenv x kind mode)
      statics ((x, v) :: valuation).

(* So do the parameters of a handler, bound to values in range. *)
Definition range_params_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (valuation valuation' : env)
    (params : list (variable * flambda_kind)) (vs : list value),
    bind_params (map fst params) vs valuation = Some valuation' ->
    forallb value_in_range vs = true ->
    known_in_range tenv statics valuation ->
    known_in_range (Typing_env.add_definitions_of_params tenv params) statics
      valuation'.

(* A name given a type keeps it: the environment knows the same
   variables, and no value changes. *)
Definition range_typed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (valuation : env) (n : name)
    (ty : flambda_type),
    known_in_range tenv statics valuation ->
    known_in_range (Typing_env.replace_equation tenv n ty) statics valuation.

(* Two [Simple]s made equal keep it. *)
Definition range_aliased_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (valuation : env)
    (canonical_element1 canonical_element2 : simple)
    (result : Typing_env.add_alias_result),
    Typing_env.add_alias tenv canonical_element1 canonical_element2
    = Some (Ok result) ->
    known_in_range tenv statics valuation ->
    known_in_range (Typing_env.add_alias_result_t result) statics valuation.

(* THE ENVIRONMENT IS NOT NAMED. The valuation has become one that
   keeps what the first environment knew, and THE SECOND ENVIRONMENT
   KNOWS NO VARIABLE THAT THE FIRST DID NOT. Where the answer of an
   equation or of a meet defines a variable, the claim about it has
   to say that the value chosen for that variable is in range;
   nothing here gives that. *)
Definition range_extended_statement : Prop :=
  ∀ (tenv tenv' : Typing_env.t) (statics : static_env)
    (valuation valuation' : env),
    (∀ x : variable,
      Typing_env.mem None tenv' (Name_var x) = true ->
      Typing_env.mem None tenv (Name_var x) = true) ->
    extended_from tenv valuation valuation' ->
    known_in_range tenv statics valuation ->
    known_in_range tenv' statics valuation'.

(* A [Let]. The property follows the [Let] with the other property,
   under any environment that knows no variable but those known
   before and the variable of the [Let]: the value that the defining
   expression gave is in range ([named_run_in_range]). *)
Definition range_follows_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x : variable) (kind : flambda_kind) (d : named)
    (tenv' : Typing_env.t),
    (∀ y : variable,
      Typing_env.mem None tenv' (Name_var y) = true ->
      y = x ∨ Typing_env.mem None tenv (Name_var y) = true) ->
    good_follows good good' tenv x kind d tenv' ->
    good_follows (with_range good) (with_range good') tenv x kind d tenv'.

(* So in the three ways of the model: the variable defined at a
   kind, ... *)
Definition range_follow_declared_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x : variable) (kind kind' : flambda_kind)
    (d : named),
    good_follows good good' tenv x kind d
      (Typing_env.add_variable_definition tenv x kind' Name_mode.normal) ->
    good_follows (with_range good) (with_range good') tenv x kind d
      (Typing_env.add_variable_definition tenv x kind' Name_mode.normal).

(* ... defined with a type, ... *)
Definition range_follow_typed_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x : variable) (kind : flambda_kind) (d : named)
    (ty : flambda_type),
    good_follows good good' tenv x kind d
      (Typing_env.replace_equation
         (Typing_env.add_variable_definition tenv x
            (FlambdaTypeGrammar.kind ty) Name_mode.normal)
         (Name_var x) ty) ->
    good_follows (with_range good) (with_range good') tenv x kind d
      (Typing_env.replace_equation
         (Typing_env.add_variable_definition tenv x
            (FlambdaTypeGrammar.kind ty) Name_mode.normal)
         (Name_var x) ty).

(* ... and made equal to a [Simple]. *)
Definition range_follow_simple_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (s : simple) (kind : flambda_kind) (result : Typing_env.add_alias_result),
    Typing_env.add_alias
      (Typing_env.add_variable_definition tenv x kind Name_mode.normal)
      (Var x) s
    = Some (Ok result) ->
    good_follows good good' tenv x declared (Simple s)
      (Typing_env.add_alias_result_t result) ->
    good_follows (with_range good) (with_range good') tenv x declared
      (Simple s) (Typing_env.add_alias_result_t result).

(* THE WORLD OF AN EXIT from a start in range is in range: its
   values, its static environment and its heap. (So the static
   environment at a use that [exits_shown] gives is in range whatever
   the property is, and the values to which the parameters of a
   handler are bound are.) *)
Definition exit_in_range_statement : Prop :=
  ∀ (e : expr) (vars : env) (statics : static_env) (hp : heap)
    (rd : read_record) (w : exit_world),
    start_in_range e vars statics hp ->
    exits_world (alone e vars statics hp rd) w ->
    forallb value_in_range (exit_values w) = true
    ∧ statics_in_range (exit_statics w)
    ∧ heap_in_range (exit_heap w).

(* ======================================================================== *)
(* A handler put where its one application is                               *)
(* ======================================================================== *)

(* Where the continuation of a non-recursive [Let_cont] is applied
   once and nothing else uses it, Simplify simplifies the handler
   under the environment of that application, with the parameters
   defined there ([application_starts]), and puts the rebuilt handler
   where the application was, under [Let]s of parameters to their
   arguments; the [Let_cont] is gone. So the handler is simplified in
   the scope of the variables that are bound between the [Let_cont]
   and the application, and no join is made. The term is made by
   Simplify's [inline_linearly_used_continuation]
   (simplify/simplify_apply_cont_expr.ml, lines 20 to 70: no trap
   action; a [Let] of each parameter to its argument in the order of
   the parameters, none where the argument is the variable of that
   parameter) and [make_new_let_bindings] of
   simplify/expr_builder.ml (the first binding outermost). Those
   files were not read to write the rules: the account of them was
   given to the writer of the rules. The rules are about the model
   only, and that the term of a rule is the one that the function
   makes is not proved here.

   Not covered: a handler of an exception; a continuation that a call
   returns to. The machine does not execute trap actions, so nothing
   is asked of them. *)

(* ANSWERS THAT SAY THE SAME AT THE EXITS OF THE TERM. The judgement
   reads the answers at the exits of the term only, from the starts
   of the judgement. So answers may be put for others that say the
   same there. (An exit of a term whose code is closed, run from
   closed static code, is by a continuation that is free in it: the
   statement after this one.) *)
Definition rebuilt_answers_at_exits_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after after' : answers) (e e' : expr),
    (∀ (vars : env) (statics : static_env) (hp : heap) (rd : read_record)
       (valuation : env) (w : exit_world),
      starts good tenv statics vars valuation ->
      static_code_closed statics ->
      start_in_range e vars statics hp ->
      exits_world (alone e vars statics hp rd) w ->
      ∀ o : ending, after' vars w o <-> after vars w o) ->
    rebuilt_under good tenv after e e' ->
    rebuilt_under good tenv after' e e'.

(* A TERM WHOSE CODE IS CLOSED, RUN FROM CLOSED STATIC CODE, LEAVES BY
   NO CONTINUATION THAT IS NOT FREE IN IT. The two premises on code
   are there for a reason: the free continuations of a term are not
   looked for in the code that a [Let_static] binds
   ([cont_free_in_expr]), and the machine runs called code under the
   two continuations of that code only, where any other continuation
   is a way out; so code that is not closed may leave by a
   continuation that is not free in the term. (That is read from the
   definitions; no such term is built here.) Compare
   FlambdaNominalSpec.unused_let_cont_statement, which is another
   fact: a [Let_cont] of a continuation that is not free in its body
   is equivalent to the body from every state, with no premise on
   code. The proof of this statement applies it. *)
Definition leaves_by_free_statement : Prop :=
  ∀ (e : expr) (vars : env) (statics : static_env) (hp : heap)
    (rd : read_record) (w : exit_world) (k : continuation),
    code_closed e = true ->
    static_code_closed statics ->
    ~ cont_free_in_expr k e ->
    exits_world (alone e vars statics hp rd) w ->
    exit_cont w <> k.

(* The variables under which the machine starts a handler with these
   parameters, defined under [vars], on the values of an exit: none
   where the machine has no step, for the kinds of the values, for
   what the handler states of its parameters, or for their number. *)
Definition handler_start (params : list variable)
    (metadata : handler_metadata) (vars : env) (w : exit_world)
    : option env :=
  if kinds_eqb (map kind_of_value (exit_values w)) (hm_params_kinds metadata)
     && values_of_subkinds (exit_statics w) (exit_values w)
          (hm_params_subkinds metadata)
  then bind_params params (exit_values w) vars
  else None.

(* Stated, so that no proof need unfold it. *)
Definition handler_start_parts_statement : Prop :=
  ∀ (params : list variable) (metadata : handler_metadata) (vars : env)
    (w : exit_world) (handler_vars : env),
    handler_start params metadata vars w = Some handler_vars
    <-> map kind_of_value (exit_values w) = hm_params_kinds metadata
        ∧ values_of_subkinds (exit_statics w) (exit_values w)
            (hm_params_subkinds metadata)
          = true
        ∧ bind_params params (exit_values w) vars = Some handler_vars.

(* [after], but for the exits by [k]: there the rebuilt term ends as
   [after] permits where the HANDLER, defined under [vars] (the
   variables that the answers are given) and started by the machine
   on the values of the exit, leaves. THOSE VARIABLES ARE THE ONES OF
   THE DEFINITION OF THE HANDLER at the rule of the [Let_cont], which
   gives the answers the variables of its start. At an application
   of [k] taken alone they are the variables of the application;
   what ties the two is [answers_through_stable_statement], for
   variables bound between that are not free in the handler with its
   parameters. Where the handler goes wrong from there, and where
   the machine has no step to the handler, the rebuilt term may end
   in any way: the [Let_cont] goes wrong there.
   THIS IS UNDER TWO GUARDS, the premises of an implication: the
   numbers of the handler are in range, and the static code at the
   exit is closed. Where one of them fails, the answers permit ANY
   ending. The definition does not prove the guards: the rule of the
   [Let_cont] has them from its start (a start in range, and closed
   static code, which stays closed along the run of a body whose
   code is closed); an application of [k] taken alone has not. *)
Definition answers_through (k : continuation) (params : list variable)
    (metadata : handler_metadata) (handler : expr) (after : answers)
    : answers :=
  fun (vars : env) (w : exit_world) (o : ending) =>
    if Pos.eqb (exit_cont w) k
    then
      numbers_in_range handler = true ->
      static_code_closed (exit_statics w) ->
      match handler_start params metadata vars w with
      | Some handler_vars =>
        behaves
          (alone handler handler_vars (exit_statics w) (exit_heap w)
             (exit_reads w))
          Goes_wrong
        ∨ ∃ w' : exit_world,
            exits_world
              (alone handler handler_vars (exit_statics w) (exit_heap w)
                 (exit_reads w))
              w'
            ∧ after vars w' o
      | None => True
      end
    else after vars w o.

(* It keeps the two properties of answers: the first for a
   continuation that is not free in the handler (the handler put
   under a [Let_cont] of that continuation is not caught by it), the
   second for variables that are not free in the handler with its
   parameters. *)
Definition answers_through_avoid_statement : Prop :=
  ∀ (k k0 : continuation) (params : list variable)
    (metadata : handler_metadata) (handler : expr) (after : answers),
    answers_avoid k after ->
    code_closed handler = true ->
    ~ cont_free_in_expr k handler ->
    answers_avoid k (answers_through k0 params metadata handler after).

Definition answers_through_stable_statement : Prop :=
  ∀ (bound : list variable) (k : continuation) (params : list variable)
    (metadata : handler_metadata) (handler : expr) (after : answers),
    answers_stable bound after ->
    (∀ x : variable,
      x ∈ bound -> ~ var_free_in_handler x (Handler params metadata handler))
    ->
    answers_stable bound (answers_through k params metadata handler after).

(* THE USE. The handler is rebuilt under an environment that the
   application starts ([application_starts]). A term that ends as the
   rebuilt handler does, from the variables of the application with
   the parameters bound to the values of the arguments, is a
   rebuilding of the application. *)
Definition apply_cont_through_rebuilt_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv target_env : Typing_env.t) (after : answers) (k : continuation)
    (params : list variable) (metadata : handler_metadata)
    (handler handler' : expr) (args : list simple)
    (action : option trap_action) (e' : expr),
    application_starts good good' params metadata tenv args target_env ->
    answers_stable params after ->
    rebuilt_under good' target_env after handler handler' ->
    (∀ (vars : env) (statics : static_env) (hp : heap) (rd : read_record)
       (valuation : env) (vs : list value) (handler_vars : env),
      starts good tenv statics vars valuation ->
      eval_simples vars args = Some vs ->
      map kind_of_value vs = hm_params_kinds metadata ->
      bind_params params vs vars = Some handler_vars ->
      ∀ o : ending,
        ends (alone e' vars statics hp rd) o
        <-> ends (alone handler' handler_vars statics hp rd) o) ->
    rebuilt_under good tenv (answers_through k params metadata handler after)
      (Apply_cont (Apply_cont_expr k args action)) e'.

(* A TERM OF THE FORM [FlambdaApplySpec.let_params] OVER THE
   PARAMETERS THAT A MASK KEEPS: the rebuilt handler under a [Let] of
   each such parameter to its argument, the first outermost, at the
   kind that the handler gives the parameter. The arguments are any
   that have the values of those of the application ([simple_as]);
   the mask fits the rebuilt handler, so a parameter that has no
   [Let] is not used; and no parameter is free in an argument, so the
   [Let]s bind the parameters as the machine does. With the mask
   that keeps all, the term is the one of
   [inline_linearly_used_continuation], as that function is written,
   where no argument is the variable of its own parameter; the rule
   then still asks ALL its premises, among them that no parameter is
   free in any argument, which is more than that. The statement
   after this one is for the term where an argument is the variable
   of its own parameter. *)
Definition apply_cont_inlined_rebuilt_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv target_env : Typing_env.t) (after : answers) (k : continuation)
    (params : list variable) (metadata : handler_metadata)
    (handler handler' : expr) (args args' : list simple)
    (action : option trap_action) (mask : option (list bool)),
    application_starts good good' params metadata tenv args target_env ->
    answers_stable params after ->
    rebuilt_under good' target_env after handler handler' ->
    Forall2 (simple_as good tenv) args args' ->
    mask_fits mask params handler' ->
    (∀ x : variable, x ∈ params -> ~ var_free_in_simples x args') ->
    rebuilt_under good tenv (answers_through k params metadata handler after)
      (Apply_cont (Apply_cont_expr k args action))
      (FlambdaApplySpec.let_params (keep_all_or mask params)
         (keep_all_or mask (hm_params_kinds metadata))
         (keep_all_or mask args') handler').

(* THE TERM OF [inline_linearly_used_continuation], AS THAT FUNCTION
   IS WRITTEN: a [Let] of each parameter to its argument in the
   order of the parameters, and NONE WHERE THE ARGUMENT IS THE
   VARIABLE OF THAT PARAMETER. A mask says which parameters have a
   [Let]. A parameter that has none is its own argument, so that it
   is bound at the application to the value that the machine gives
   the parameter; or it is not free in the rebuilt handler. The
   parameters are distinct; the mask has an entry for each; and no
   parameter that has a [Let] is free in an argument that has one
   (an argument may name a parameter that has no [Let]). That
   Simplify's term is of this form, with the mask that drops the
   parameters that are their own arguments and no other, is not
   proved here. *)
Definition apply_cont_inlined_id_rebuilt_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv target_env : Typing_env.t) (after : answers) (k : continuation)
    (params : list variable) (metadata : handler_metadata)
    (handler handler' : expr) (args args' : list simple)
    (action : option trap_action) (mask : list bool),
    application_starts good good' params metadata tenv args target_env ->
    answers_stable params after ->
    rebuilt_under good' target_env after handler handler' ->
    Forall2 (simple_as good tenv) args args' ->
    distinct params = true ->
    length mask = length params ->
    (∀ (x : variable) (a : simple),
      (x, a) ∈ dropped mask (combine params args') ->
      a = Var x ∨ ~ var_free_in_expr x handler') ->
    (∀ x : variable,
      x ∈ keep mask params -> ~ var_free_in_simples x (keep mask args')) ->
    rebuilt_under good tenv (answers_through k params metadata handler after)
      (Apply_cont (Apply_cont_expr k args action))
      (FlambdaApplySpec.let_params (keep mask params)
         (keep mask (hm_params_kinds metadata)) (keep mask args') handler').

(* THE [Let_cont], GONE. The body rebuilt with its exits by [k]
   answered through the handler is a rebuilding of the [Let_cont].
   Nothing is asked of the handler here: it is rebuilt where [k] is
   applied. *)
Definition let_cont_through_rebuilt_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (k : continuation) (params : list variable)
    (metadata : handler_metadata) (handler body body' : expr),
    code_closed body = true ->
    rebuilt_under good tenv (answers_through k params metadata handler after)
      body body' ->
    rebuilt_under good tenv after
      (Let_cont_non_recursive k (Handler params metadata handler) body) body'.

(* THE WAY DOWN. Every exit of the [Let_cont] is COVERED by the uses
   of its body with those of its handler: it is one of the two lists
   together, which may list more. The handler is taken from one
   recorded use of [k]: a premise says that every exit of the body by
   [k] is that use. That is a cover too: it does not say that the
   text has one application of [k], nor that a run reaches one. The
   exits of the handler are shown from the start that the
   application gives ([application_starts]), under the variables of
   that use. The machine starts the handler under the variables of
   the [Let_cont]; the two agree on what the handler uses, since the
   valuation of the use keeps what the place of the [Let_cont] knew
   ([within]) and every variable that is free in the handler, but
   for its parameters, may occur in terms at both places. One
   property is kept all the way. *)
Definition let_cont_through_exits_shown_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv tenv_use target_env : Typing_env.t) (k k0 : continuation)
    (params : list variable) (metadata metadata0 : handler_metadata)
    (handler body : expr) (args : list simple)
    (uses_body uses_handler : list (Typing_env.t * list simple)),
    code_closed body = true ->
    (∀ x : variable,
      var_free_in_handler x (Handler params metadata handler) ->
      in_scope_in_terms tenv x ∧ in_scope_in_terms tenv_use x) ->
    (∀ vars_outer : env,
      exits_shown (within good tenv vars_outer) tenv body k metadata
        [(tenv_use, args)]) ->
    application_starts good good params metadata tenv_use args target_env ->
    exits_shown good tenv body k0 metadata0 uses_body ->
    exits_shown good target_env handler k0 metadata0 uses_handler ->
    exits_shown good tenv
      (Let_cont_non_recursive k (Handler params metadata handler) body) k0
      metadata0 (uses_body ++ uses_handler).

(* ======================================================================== *)
(* A recursive [Let_cont]                                                   *)
(* ======================================================================== *)

(* The handlers of a recursive [Let_cont] are in scope in its body and
   in one another. Run alone, it is its body run alone and then, where
   that leaves by a continuation of the group, the handler of that
   continuation run alone on the values of the exit, with its
   parameters bound over the variables of the [Let_cont]; and so on
   from handler to handler, until one leaves by a continuation that
   is not of the group. (A group of which a handler binds something
   static goes wrong at once: FlambdaSemanticsSpec.step.) Of two
   handlers of one name the machine takes the first, and so do the
   rules: they speak of the handler that [lookup] finds.

   WHAT OF SIMPLIFY THE RULES ARE FOR: the recursive case of a
   [Let_cont] (simplify/simplify_let_cont_expr.ml; the lines 1476 and
   1754 of it were given to the writer of these rules, with this
   account, and NOT READ BY THE WRITER OF THESE RULES). By that
   account each handler that an exit reaches is simplified ONCE,
   under ONE environment, made before the applications inside the
   handlers are known; a handler that no exit reaches is not
   simplified. THE RULES SAY LESS THAN THE ACCOUNT. A rule is given
   [target], which gives each continuation of the group one
   environment or none, the same wherever the rule speaks of that
   continuation. A handler that has an environment is rebuilt under
   it; of one that has none no rebuilding is asked. No rule counts
   how many times Simplify simplifies a handler, and none says that
   a run enters a handler that has an environment: [target] may
   give an environment to a handler that no run enters. The rules
   are about the model only: that an environment of Simplify is one
   that every entry starts ([entries_admit]) is not proved here, and
   neither is it that the term of a rule is the one that Simplify
   makes.

   THE MODEL HAS NO NOTION OF AN INVARIANT PARAMETER of a group: each
   handler lists all its parameters (FlambdaModel.v), and nothing
   constrains what a handler passes to a continuation of the group.
   The rules need none. Where an environment says of a parameter
   more than its kind, and that is true at the entries from the
   handlers only because the handlers pass the parameter on
   unchanged, that fact about the term is owed by who shows
   [entries_admit].

   WHERE A HANDLER HAS NO ENVIRONMENT. [target] may give none to a
   handler only where NO ENTRY THAT THE RULES COUNT reaches it
   ([entries_admit], by [exits_admit_outside]): no exit by its
   continuation, of the body or of a handler that has an
   environment, from a start under the environment of that term
   with closed static code and in range, with values of the kinds
   of the handler, of what it states of them, and in the number of
   its parameters. An exit by its continuation that is not such an
   entry is not excluded. Of such a handler no rebuilding is asked
   ([handlers_rebuilt]): it may stay, change or go. WHAT THE WAY UP
   ASKS OF THE WHOLE REBUILT GROUP IT ASKS STILL, whatever [target]
   gives: the code of the rebuilt term is closed; the rebuilt group
   binds nothing static if the group binds nothing static (the
   machine tests the whole group); it binds no continuation that
   the group does not; and the answers avoid every continuation
   that it binds. A handler that has an environment keeps its
   continuation, its parameters and its metadata. NOT COVERED: a
   handler that has an environment and loses parameters or gains
   some, or whose metadata changes (one that has none may change in
   any way that the premises on the whole group allow); a group
   whose continuations are renamed; a handler of an exception. *)

(* [after], but for the exits by the continuations [ks], where the
   rebuilt term leaves as the term does. *)
Definition answers_same_among (ks : list continuation) (after : answers)
    : answers :=
  fun (vars : env) (w : exit_world) (o : ending) =>
    if among (exit_cont w) ks then o = Leaves w else after vars w o.

(* It keeps the two properties of answers. *)
Definition answers_same_among_avoid_statement : Prop :=
  ∀ (k : continuation) (ks : list continuation) (after : answers),
    answers_avoid k after -> answers_avoid k (answers_same_among ks after).

Definition answers_same_among_stable_statement : Prop :=
  ∀ (params : list variable) (ks : list continuation) (after : answers),
    answers_stable params after ->
    answers_stable params (answers_same_among ks after).

(* Every exit of the term by [k] admits [target] for a handler with
   these parameters that is DEFINED OUTSIDE THE TERM: under variables
   [def_vars], over which the term runs with the variables [bound]
   bound, to any values. With the parameters bound over [def_vars] to
   the values of the exit, a run starts under the environment
   [target]. WHERE [target] IS NO ENVIRONMENT, THE TERM HAS NO SUCH
   EXIT: none by [k] with values of the kinds of the handler, of what
   it states of them and in their number, from a start. The property
   of the valuations is one for each place of a definition: [good] is
   given the variables of that place, and it is the same at the start
   of the term and at the start of the handler ([within good outer]
   is such a property). With no variable bound, the handler is
   defined where the run starts, as in [exits_admit]. *)
Definition exits_admit_outside
    (good : env -> Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (bound : list variable) (e : expr)
    (k : continuation) (params : list variable) (metadata : handler_metadata)
    (target : option Typing_env.t) : Prop :=
  ∀ (def_vars : env) (bound_values : list value) (vars : env)
    (statics : static_env) (hp : heap) (rd : read_record) (w : exit_world)
    (handler_vars valuation : env),
    bind_params bound bound_values def_vars = Some vars ->
    starts (good def_vars) tenv statics vars valuation ->
    static_code_closed statics ->
    start_in_range e vars statics hp ->
    exits_world (alone e vars statics hp rd) w ->
    exit_cont w = k ->
    map kind_of_value (exit_values w) = hm_params_kinds metadata ->
    values_of_subkinds (exit_statics w) (exit_values w)
      (hm_params_subkinds metadata)
    = true ->
    bind_params params (exit_values w) def_vars = Some handler_vars ->
    match target with
    | Some target_env =>
      ∃ valuation' : env,
        starts (good def_vars) target_env (exit_statics w) handler_vars
          valuation'
    | None => False
    end.

(* With no variable bound it follows from [exits_admit] at the
   property of each place; ... *)
Definition exits_admit_outside_here_statement : Prop :=
  ∀ (good : env -> Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (e : expr) (k : continuation)
    (params : list variable) (metadata : handler_metadata)
    (target : Typing_env.t),
    (∀ def_vars : env,
      exits_admit (good def_vars) (good def_vars) tenv e k params metadata
        target) ->
    exits_admit_outside good tenv [] e k params metadata (Some target).

(* ... and with no environment, from the way down that records no use
   of [k]: every exit of the term by [k] is one of no uses. *)
Definition exits_admit_outside_none_statement : Prop :=
  ∀ (good : env -> Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (bound : list variable) (e : expr)
    (k : continuation) (params : list variable) (metadata : handler_metadata),
    (∀ def_vars : env, exits_shown (good def_vars) tenv e k metadata []) ->
    exits_admit_outside good tenv bound e k params metadata None.

(* THE ENTRIES OF THE HANDLERS. [target] gives a continuation of the
   group the environment of its handler, or none. Every entry into a
   handler of the group starts a run under the environment of that
   handler, with a valuation that keeps what the place of the
   [Let_cont] knew ([within]): an entry from the body, which starts
   under the environment of the [Let_cont]; and an entry from a
   handler of the group that has an environment, which starts under
   it with its parameters bound. Where a handler has no environment
   there is no such entry into it, from either ([exits_admit_outside]
   says which exits are entries). NOTHING HERE SAYS HOW THE ENVIRONMENTS
   ARE MADE: where the environment of a handler says of a parameter
   more than its kind, who shows the entries owes that every
   application of the continuation, in the body and in the handlers,
   gives the parameter a value of which that holds. *)
Definition entries_admit (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (target : continuation -> option Typing_env.t)
    (handlers : list (continuation * continuation_handler)) (body : expr)
    : Prop :=
  ∀ (k : continuation) (params : list variable) (metadata : handler_metadata)
    (handler : expr),
    lookup k handlers = Some (Handler params metadata handler) ->
    exits_admit_outside (within good tenv) tenv [] body k params metadata
      (target k)
    ∧ ∀ (k_from : continuation) (params_from : list variable)
        (metadata_from : handler_metadata) (handler_from : expr)
        (target_from : Typing_env.t),
        lookup k_from handlers
        = Some (Handler params_from metadata_from handler_from) ->
        target k_from = Some target_from ->
        exits_admit_outside (within good tenv) target_from params_from
          handler_from k params metadata (target k).

(* THE HANDLERS REBUILT. Each handler of the group that has an
   environment has, in the rebuilt group, a handler of the same
   continuation with the same parameters and the same metadata, and
   that one is a rebuilding of it under its environment. Of a
   handler that has no environment THIS asks nothing; what the way
   up asks of the whole rebuilt group stands. *)
Definition handlers_rebuilt (good : Typing_env.t -> static_env -> env -> Prop)
    (target : continuation -> option Typing_env.t) (after : answers)
    (handlers handlers' : list (continuation * continuation_handler)) : Prop :=
  ∀ (k : continuation) (params : list variable) (metadata : handler_metadata)
    (handler : expr) (target_env : Typing_env.t),
    lookup k handlers = Some (Handler params metadata handler) ->
    target k = Some target_env ->
    ∃ handler' : expr,
      lookup k handlers' = Some (Handler params metadata handler')
      ∧ rebuilt_under good target_env after handler handler'.

(* Two groups given handler by handler, in the same order: the same
   continuation, parameters and metadata at each place, and the
   second handler a rebuilding of the first where the continuation
   has an environment. Then the handlers are rebuilt, and the second
   group binds no continuation that the first does not. *)
Definition handler_rebuilt (good : Typing_env.t -> static_env -> env -> Prop)
    (target : continuation -> option Typing_env.t) (after : answers)
    (h h' : continuation * continuation_handler) : Prop :=
  match h, h' with
  | (k, Handler params metadata handler),
    (k', Handler params' metadata' handler') =>
    k' = k
    ∧ params' = params
    ∧ metadata' = metadata
    ∧ ∀ target_env : Typing_env.t,
        target k = Some target_env ->
        rebuilt_under good target_env after handler handler'
  end.

Definition handlers_rebuilt_in_order_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop)
    (target : continuation -> option Typing_env.t) (after : answers)
    (handlers handlers' : list (continuation * continuation_handler)),
    Forall2 (handler_rebuilt good target after) handlers handlers' ->
    handlers_rebuilt good target after handlers handlers'
    ∧ ∀ k : continuation,
        lookup k handlers = None -> lookup k handlers' = None.

(* THE WAY UP. The body is rebuilt with the exits by the continuations
   of the group left as they are, and so is each handler that has an
   environment, under that environment ([handlers_rebuilt]); every
   entry into a handler starts a run under the environment of that
   handler ([entries_admit]): the rebuilt group around the rebuilt
   body is a rebuilding of the [Let_cont]. UNDER ALL THE PREMISES:
   the code of the two terms is closed; the rebuilt handlers bind
   nothing static if the handlers bind nothing static; the rebuilt
   group binds no continuation that the group does not; the answers
   avoid every continuation that the rebuilt group binds
   ([answers_avoid]); and they say the same with the parameters of a
   handler bound ([answers_stable]), for each handler that has an
   environment. *)
Definition let_cont_rec_rebuilt_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (target : continuation -> option Typing_env.t) (after : answers)
    (handlers handlers' : list (continuation * continuation_handler))
    (body body' : expr),
    code_closed (Let_cont_recursive handlers body) = true ->
    code_closed (Let_cont_recursive handlers' body') = true ->
    (handlers_bind_statics handlers = false ->
     handlers_bind_statics handlers' = false) ->
    (∀ k : continuation,
      lookup k handlers = None -> lookup k handlers' = None) ->
    (∀ k : continuation,
      lookup k handlers' <> None -> answers_avoid k after) ->
    (∀ (k : continuation) (params : list variable)
       (metadata : handler_metadata) (handler : expr),
      lookup k handlers = Some (Handler params metadata handler) ->
      target k <> None ->
      answers_stable params after) ->
    entries_admit good tenv target handlers body ->
    rebuilt_under good tenv (answers_same_among (map fst handlers) after) body
      body' ->
    handlers_rebuilt good target (answers_same_among (map fst handlers) after)
      handlers handlers' ->
    rebuilt_under good tenv after (Let_cont_recursive handlers body)
      (Let_cont_recursive handlers' body').

(* THE WAY DOWN. Every exit of the [Let_cont] is COVERED by one list
   of uses that covers the exits of the body and those of each
   handler that has an environment, the handler started under that
   environment with a valuation that keeps what the place of the
   [Let_cont] knew. It is a cover: the list may say more than the
   exits that there are; it does not say that a run reaches a
   handler. *)
Definition let_cont_rec_exits_shown_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (target : continuation -> option Typing_env.t) (k0 : continuation)
    (metadata0 : handler_metadata)
    (handlers : list (continuation * continuation_handler)) (body : expr)
    (uses : list (Typing_env.t * list simple)),
    code_closed (Let_cont_recursive handlers body) = true ->
    entries_admit good tenv target handlers body ->
    exits_shown good tenv body k0 metadata0 uses ->
    (∀ (k : continuation) (params : list variable)
       (metadata : handler_metadata) (handler : expr)
       (target_env : Typing_env.t),
      lookup k handlers = Some (Handler params metadata handler) ->
      target k = Some target_env ->
      ∀ def_vars : env,
        exits_shown (within good tenv def_vars) target_env handler k0
          metadata0 uses) ->
    exits_shown good tenv (Let_cont_recursive handlers body) k0 metadata0
      uses.

(* ======================================================================== *)
(* An exit at which every ending is permitted                               *)
(* ======================================================================== *)

(* WHAT OF SIMPLIFY THE RULES ARE FOR: a continuation that is
   unreachable on the way up. THE ACCOUNT WAS GIVEN TO THE WRITER OF
   THESE RULES, by the writer of the theorems about Simplify's
   [Switch], with the files and lines below. OF ITS FIVE PLACES IN
   THE COMPILER, ONE HAD BEEN READ BY THE WRITER OF THESE RULES,
   earlier and for the shortcut: simplify/simplify_let_cont_expr.ml,
   lines 740 to 767, which have the lines of the first place below.
   THE FOUR OTHERS, AND SIMPLIFY'S ROCQ TEXT, WERE NOT READ BY THE
   WRITER OF THESE RULES. By that account:
   - a continuation is recorded as unreachable in the upwards
     environment at one place, where the handler of a non-recursive
     [Let_cont] has been rebuilt to [Invalid]
     (simplify/simplify_let_cont_expr.ml, lines 748 to 751 and 762
     to 765, with the test of simplify/rebuilt_expr.ml, lines 86 to
     93, and simplify/env/upwards_env.ml, lines 136 to 137); and not
     for every such handler: not for the handler of an exception,
     nor where the continuation has one use that is put in its
     place, nor where terms are not rebuilt or a flag keeps such
     handlers;
   - the way up of a [Switch] drops an arm that applies such a
     continuation (simplify/simplify_switch_expr.ml, lines 102 to
     108, 132 and 143 to 146);
   - and where one arm is then left, or the arms left have one
     [Apply_cont], the [Switch] becomes that ONE [Apply_cont]
     (simplify/expr_builder.ml, lines 464 to 491).
   So a [Switch] on a variable that may be 0 or 1, with an arm for
   each, may be rebuilt to the [Apply_cont] of its arm for 0: from a
   start where the variable is 1 the term leaves by the unreachable
   continuation, and the rebuilt term leaves by another. THE ACCOUNT
   DOES NOT SAY what Simplify makes of the [Let_cont] itself; the
   rule below is of a [Let_cont] that is gone, and who uses it owes
   that.

   THE READING. At an exit by a continuation that is unreachable the
   answers permit EVERY ENDING ([answers_any_at]). (Answers that
   permit only [Fails] there are too strong: the rebuilt [Switch]
   above does not fail.) It is what [answers_through] says where the
   handler goes wrong or does not start. The rule below of a
   [Let_cont] that is gone says when a continuation may be read so:
   its handler is rebuilt to [Invalid]. NO DEFINITION AND NO RULE
   ABOVE CHANGES. That the upwards environment of Simplify is read
   in this way, and that the term of a rule is the one that Simplify
   makes, is not proved here. *)

(* A THIRD PROPERTY OF ANSWERS, beside [answers_avoid] and
   [answers_stable]: where they permit [Fails] at an exit, they
   permit every ending there. WHAT IT IS NOT: it is not the reading
   of answers that [rebuilt_under] states (a caller lets the rebuilt
   term fail only where the term around goes wrong), and it does not
   enforce that reading. Answers of that reading need not have it:
   [answers_forwarded] says [Fails] and nothing else where an
   argument of the forwarded application has no value. And answers
   that permit every ending at every exit have it. WHAT IS TRUE:
   where the term around goes wrong after an exit a refinement may
   do anything, so answers MAY permit every ending there; the
   property says of some answers that they do. SO IT IS A PREMISE of
   the rules that need it: nothing gives it of the answers of a
   caller. The answers of the top have it ([answers_same] never
   permits [Fails]); the forms above keep it, but
   [answers_forwarded]; and [answers_closed] makes answers that have
   it. *)
Definition answers_fail_any (after : answers) : Prop :=
  ∀ (vars : env) (w : exit_world),
    after vars w Fails -> ∀ o : ending, after vars w o.

(* [after], but for the exits by [k], where every ending is
   permitted. *)
Definition answers_any_at (k : continuation) (after : answers) : answers :=
  fun (vars : env) (w : exit_world) (o : ending) =>
    if Pos.eqb (exit_cont w) k then True else after vars w o.

(* [after], and every ending where [after] permits [Fails]. *)
Definition answers_closed (after : answers) : answers :=
  fun (vars : env) (w : exit_world) (o : ending) =>
    after vars w o ∨ after vars w Fails.

(* The answers of the top have the property, and the forms keep it. *)
Definition answers_same_fail_any_statement : Prop :=
  answers_fail_any answers_same.

Definition answers_same_at_fail_any_statement : Prop :=
  ∀ (k : continuation) (after : answers),
    answers_fail_any after -> answers_fail_any (answers_same_at k after).

Definition answers_same_among_fail_any_statement : Prop :=
  ∀ (ks : list continuation) (after : answers),
    answers_fail_any after -> answers_fail_any (answers_same_among ks after).

Definition answers_dropping_fail_any_statement : Prop :=
  ∀ (k : continuation) (mask : option (list bool)) (after : answers),
    answers_fail_any after -> answers_fail_any (answers_dropping k mask after).

Definition answers_through_fail_any_statement : Prop :=
  ∀ (k : continuation) (params : list variable) (metadata : handler_metadata)
    (handler : expr) (after : answers),
    answers_fail_any after ->
    answers_fail_any (answers_through k params metadata handler after).

(* [answers_any_at] keeps the three properties. *)
Definition answers_any_at_fail_any_statement : Prop :=
  ∀ (k : continuation) (after : answers),
    answers_fail_any after -> answers_fail_any (answers_any_at k after).

Definition answers_any_at_avoid_statement : Prop :=
  ∀ (k k0 : continuation) (after : answers),
    answers_avoid k after -> answers_avoid k (answers_any_at k0 after).

Definition answers_any_at_stable_statement : Prop :=
  ∀ (params : list variable) (k : continuation) (after : answers),
    answers_stable params after ->
    answers_stable params (answers_any_at k after).

(* [answers_closed after] has the property, whatever [after] is, and
   keeps the two others; it permits what [after] permits; it says
   what [after] says where [after] has the property; ... *)
Definition answers_closed_fail_any_statement : Prop :=
  ∀ after : answers, answers_fail_any (answers_closed after).

Definition answers_closed_avoid_statement : Prop :=
  ∀ (k : continuation) (after : answers),
    answers_avoid k after -> answers_avoid k (answers_closed after).

Definition answers_closed_stable_statement : Prop :=
  ∀ (params : list variable) (after : answers),
    answers_stable params after -> answers_stable params (answers_closed after).

Definition answers_closed_permits_statement : Prop :=
  ∀ (after : answers) (vars : env) (w : exit_world) (o : ending),
    after vars w o -> answers_closed after vars w o.

Definition answers_closed_same_statement : Prop :=
  ∀ (after : answers) (vars : env) (w : exit_world) (o : ending),
    answers_fail_any after ->
    answers_closed after vars w o <-> after vars w o.

(* ... and it is the LEAST such answers: answers that permit what
   [after] permits and have the property permit what
   [answers_closed after] permits. *)
Definition answers_closed_least_statement : Prop :=
  ∀ after after' : answers,
    (∀ (vars : env) (w : exit_world) (o : ending),
      after vars w o -> after' vars w o) ->
    answers_fail_any after' ->
    ∀ (vars : env) (w : exit_world) (o : ending),
      answers_closed after vars w o -> after' vars w o.

(* WEAKER ANSWERS. A rebuilding under some answers is one under
   answers that, at the exits of the term from the starts of the
   judgement, permit every ending that the first permit, and answer
   only where the first answer or they permit [Fails]. *)
Definition rebuilt_answers_weaker_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after after' : answers) (e e' : expr),
    (∀ (vars : env) (statics : static_env) (hp : heap) (rd : read_record)
       (valuation : env) (w : exit_world),
      starts good tenv statics vars valuation ->
      static_code_closed statics ->
      start_in_range e vars statics hp ->
      exits_world (alone e vars statics hp rd) w ->
      (∀ o : ending, after vars w o -> after' vars w o)
      ∧ ((∃ o : ending, after' vars w o) ->
         ~ after' vars w Fails ->
         ∃ o : ending, after vars w o)) ->
    rebuilt_under good tenv after e e' ->
    rebuilt_under good tenv after' e e'.

(* So a rebuilding under some answers is one under their closure. *)
Definition rebuilt_closed_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (e e' : expr),
    rebuilt_under good tenv after e e' ->
    rebuilt_under good tenv (answers_closed after) e e'.

(* THE LEAF. Where the answers permit every ending at the exits by
   the continuation of an [Apply_cont], any term is a rebuilding of
   it. ([apply_cont_rebuilt_statement] does not give it: it asks
   that the rebuilt term leaves with every world that the answers
   permit at the exit, and answers that permit every ending permit
   more than one.) *)
Definition apply_cont_any_rebuilt_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (ac : apply_cont) (e' : expr),
    (∀ (vars : env) (w : exit_world) (o : ending),
      exit_cont w = ac_continuation ac -> after vars w o) ->
    rebuilt_under good tenv after (Apply_cont ac) e'.

(* THE [Let_cont] GONE. A non-recursive [Let_cont] whose handler is
   rebuilt to [Invalid]: the body, rebuilt with every ending
   permitted at its exits by [k], is a rebuilding of the [Let_cont].
   UNDER ALL THE PREMISES: the code of the body is closed; the
   answers have [answers_fail_any], and [answers_stable] of the
   parameters; every exit of the body by [k] admits the environment
   of the handler ([exits_admit]); and the handler is rebuilt to
   [Invalid] under that environment: from each of its starts it goes
   wrong, or it leaves at an exit where the answers permit [Fails],
   and so every ending. NO [answers_avoid k after] IS ASKED: the
   rebuilt body may still leave by [k], which nothing of the rebuilt
   term binds, and the answers of the [Let_cont] permit that ending
   where the [Let_cont] leaves, or the [Let_cont] goes wrong. The
   way down is [let_cont_exits_shown_statement] as it is: the exits
   of the handler are among its uses, and
   [wrong_exits_shown_statement] gives none where the handler goes
   wrong from every start. *)
Definition let_cont_invalid_rebuilt_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv target : Typing_env.t) (after : answers) (k : continuation)
    (params : list variable) (metadata : handler_metadata)
    (handler body body' : expr),
    code_closed body = true ->
    answers_fail_any after ->
    answers_stable params after ->
    exits_admit good good' tenv body k params metadata target ->
    rebuilt_under good' target after handler Invalid ->
    rebuilt_under good tenv (answers_any_at k after) body body' ->
    rebuilt_under good tenv after
      (Let_cont_non_recursive k (Handler params metadata handler) body) body'.

(* THE SHORTCUT, WITH THE CLOSED ANSWERS. [answers_forwarded] NEED
   NOT HAVE [answers_fail_any]: where an argument of the forwarded
   application has no value it says [Fails] and nothing else. So a
   rule that needs the property cannot be used, as it is, on a body
   rebuilt under it. This is [let_cont_forwarded_rebuilt_statement]
   with the body rebuilt under the closure of those answers, and
   with [answers_fail_any after]: the property is used where the
   forwarded application has no value. A rebuilding under
   [answers_forwarded] is one under its closure
   ([rebuilt_closed_statement]), so the leaf
   [apply_cont_forwarded_rebuilt_statement] serves as it is. *)
Definition let_cont_forwarded_closed_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv target_env : Typing_env.t) (after : answers) (k : continuation)
    (params : list variable) (metadata : handler_metadata) (handler : expr)
    (target : apply_cont) (body body' : expr),
    code_closed body = true ->
    distinct params = true ->
    answers_fail_any after ->
    answers_stable params after ->
    exits_admit good good' tenv body k params metadata target_env ->
    rebuilt_under good tenv
      (answers_closed (answers_forwarded k params target after)) body body' ->
    rebuilt_under good' target_env after handler (Apply_cont target) ->
    rebuilt_under good tenv after
      (Let_cont_non_recursive k (Handler params metadata handler) body) body'.

(* ======================================================================== *)
(* A continuation that stays: its handler accepts the values, or not        *)
(* ======================================================================== *)

(* WHY ANOTHER FORM OF ANSWERS. The form above for a [Let_cont] that
   stays, [answers_dropping k mask (answers_same_at k after)], says
   of EVERY exit by [k] that the rebuilt term leaves by [k] with the
   values kept. An [Apply_cont] of [k] rebuilt with the arguments
   kept does so whatever its arguments are
   ([apply_cont_dropping_rebuilt_statement]). A term that leaves by
   [k] with values that it does not choose need not: a call that
   returns or raises to [k] leaves with what the machine makes of the
   call (what the code that runs gives or, where the call is a
   partial application, its value, with no code run), and the machine
   lets code raise any number of values
   (FlambdaSemanticsSpec.apply_cont_value: a way out tests nothing).
   Kept as it is, such a call leaves with all the values, and the
   form above asks that it leave with as many as the mask has.

   Where the handler of [k] does not accept the values of an exit,
   the [Let_cont] of [k] goes wrong there, and a refinement may do
   anything. So the answers of the body may permit EVERY ENDING at
   such an exit. The form below does, and says what the form above
   says where the handler accepts the values. The form above permits
   no more than this one ([answers_kept_at_permits_statement]), so a
   rebuilding under it is one under this one
   ([rebuilt_kept_at_statement]): the rules of an [Apply_cont] serve
   as they are. THE RULE OF THE [Let_cont]
   ([let_cont_kept_rebuilt_statement]) is the rule above with the
   body rebuilt under this form. NO DEFINITION AND NO RULE ABOVE
   CHANGES. *)

(* The handler with this metadata accepts the values of the exit:
   they are of the kinds that it gives its parameters, and of what
   it states of them. It is the test of the machine before it binds
   the parameters ([handler_start]). *)
Definition accepts (metadata : handler_metadata) (w : exit_world) : Prop :=
  map kind_of_value (exit_values w) = hm_params_kinds metadata
  ∧ values_of_subkinds (exit_statics w) (exit_values w)
      (hm_params_subkinds metadata)
    = true.

(* [after], but for the exits by [k]: where the handler accepts the
   values of the exit, the rebuilt term leaves by [k] with the values
   that the mask keeps; where it does not, every ending is
   permitted. *)
Definition answers_kept_at (k : continuation) (metadata : handler_metadata)
    (mask : option (list bool)) (after : answers) : answers :=
  fun (vars : env) (w : exit_world) (o : ending) =>
    if Pos.eqb (exit_cont w) k
    then accepts metadata w -> o = Leaves (world_kept mask w)
    else after vars w o.

(* Stated, so that no proof need unfold it. *)
Definition answers_kept_at_parts_statement : Prop :=
  ∀ (k : continuation) (metadata : handler_metadata)
    (mask : option (list bool)) (after : answers) (vars : env)
    (w : exit_world) (o : ending),
    (exit_cont w = k ->
     accepts metadata w ->
     answers_kept_at k metadata mask after vars w o
     <-> o = Leaves (world_kept mask w))
    ∧ (exit_cont w = k ->
       ~ accepts metadata w ->
       answers_kept_at k metadata mask after vars w o)
    ∧ (exit_cont w <> k ->
       answers_kept_at k metadata mask after vars w o <-> after vars w o).

(* It keeps the three properties of answers. *)
Definition answers_kept_at_avoid_statement : Prop :=
  ∀ (k k0 : continuation) (metadata : handler_metadata)
    (mask : option (list bool)) (after : answers),
    answers_avoid k after ->
    answers_avoid k (answers_kept_at k0 metadata mask after).

Definition answers_kept_at_stable_statement : Prop :=
  ∀ (params : list variable) (k : continuation) (metadata : handler_metadata)
    (mask : option (list bool)) (after : answers),
    answers_stable params after ->
    answers_stable params (answers_kept_at k metadata mask after).

Definition answers_kept_at_fail_any_statement : Prop :=
  ∀ (k : continuation) (metadata : handler_metadata)
    (mask : option (list bool)) (after : answers),
    answers_fail_any after ->
    answers_fail_any (answers_kept_at k metadata mask after).

(* The form of a [Let_cont] that stays, above, permits no more. *)
Definition answers_kept_at_permits_statement : Prop :=
  ∀ (k : continuation) (metadata : handler_metadata)
    (mask : option (list bool)) (after : answers) (vars : env)
    (w : exit_world) (o : ending),
    answers_dropping k mask (answers_same_at k after) vars w o ->
    answers_kept_at k metadata mask after vars w o.

(* So a rebuilding under that form is one under this one. *)
Definition rebuilt_kept_at_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (k : continuation) (metadata : handler_metadata)
    (mask : option (list bool)) (e e' : expr),
    rebuilt_under good tenv (answers_dropping k mask (answers_same_at k after))
      e e' ->
    rebuilt_under good tenv (answers_kept_at k metadata mask after) e e'.

(* THE [Let_cont] THAT STAYS. As [let_cont_dropping_rebuilt_statement],
   UNDER ALL ITS PREMISES, but the body is rebuilt under the form of
   this section, with the metadata of the handler of the term. With
   no mask the rebuilt handler keeps its parameters. *)
Definition let_cont_kept_rebuilt_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv target : Typing_env.t) (after : answers) (k : continuation)
    (params : list variable) (metadata metadata' : handler_metadata)
    (mask : option (list bool)) (handler handler' body body' : expr),
    code_closed body = true ->
    code_closed body' = true ->
    answers_avoid k after ->
    answers_stable params after ->
    mask_fits mask params handler' ->
    metadata_kept mask metadata metadata' ->
    exits_admit good good' tenv body k params metadata target ->
    rebuilt_under good tenv (answers_kept_at k metadata mask after) body
      body' ->
    rebuilt_under good' target after handler handler' ->
    rebuilt_under good tenv after
      (Let_cont_non_recursive k (Handler params metadata handler) body)
      (Let_cont_non_recursive k
         (Handler (keep_all_or mask params) metadata' handler') body').

(* ======================================================================== *)
(* A [Let_cont] that is not made again                                      *)
(* ======================================================================== *)

(* WHAT OF SIMPLIFY THE RULES ARE FOR: three results of a
   non-recursive [Let_cont] that is not made again. THE ACCOUNT WAS
   GIVEN TO THE WRITER OF THESE RULES, by the writer of the theorems
   about Simplify's [Let_cont], with the file and the lines; THE
   WRITER OF THESE RULES READ NONE OF THOSE LINES (other lines of
   that file were read earlier, for the shortcut: 740 to 767). By
   that account, in simplify/simplify_let_cont_expr.ml:
   - where the continuation has no use on the way down, the handler
     is not simplified and the result is the rebuilt body (in the
     function [simplify_handlers], which is at line 1590: lines 1617
     to 1635);
   - on the way up (the function [rebuild_let_cont], at line 383),
     by the count of the free occurrences of the continuation in the
     rebuilt body (lines 415 to 422; a comment there says that uses
     in trap actions are not counted): at none, the result is the
     rebuilt body (lines 426 to 430 and 443 to 444); where the
     rebuilt body is one application of it with no argument and no
     trap action, the result is the rebuilt handler (lines 446 to
     465); otherwise the [Let_cont] is made (lines 466 to 481).
   The rules are about the model only: that the term of a rule is
   the one that Simplify makes is not proved here. *)

(* A term that has no exit by [k] that the handler accepts admits
   any environment for a handler, with any property. *)
Definition exits_admit_none_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (e : expr) (k : continuation)
    (params : list variable) (metadata : handler_metadata)
    (target : Typing_env.t),
    exits_shown good tenv e k metadata [] ->
    exits_admit good good' tenv e k params metadata target.

(* NO USE. The body has no exit by [k] that the handler accepts: the
   body, rebuilt with every ending permitted at its exits by [k], is
   a rebuilding of the [Let_cont]. Nothing is asked of the handler,
   and of the answers neither [answers_fail_any] nor
   [answers_stable]: at an exit of the body by [k] the [Let_cont]
   goes wrong. *)
Definition let_cont_no_use_rebuilt_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (k : continuation) (params : list variable)
    (metadata : handler_metadata) (handler body body' : expr),
    code_closed body = true ->
    exits_shown good tenv body k metadata [] ->
    rebuilt_under good tenv (answers_any_at k after) body body' ->
    rebuilt_under good tenv after
      (Let_cont_non_recursive k (Handler params metadata handler) body) body'.

(* THE REBUILT BODY IS ONE APPLICATION OF THE CONTINUATION, of a
   handler that has no parameter: the rebuilt handler may be put for
   the rebuilt [Let_cont]. (That [Let_cont] run alone is its handler
   run alone, after two steps.) *)
Definition rebuilt_let_cont_jump_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (e : expr) (k : continuation)
    (metadata : handler_metadata) (handler : expr),
    hm_params_kinds metadata = [] ->
    rebuilt_under good tenv after e
      (Let_cont_non_recursive k (Handler [] metadata handler)
         (Apply_cont (Apply_cont_expr k [] None))) ->
    rebuilt_under good tenv after e handler.

(* THE CONTINUATION IS NOT FREE IN THE REBUILT BODY, whose code is
   closed: the rebuilt body may be put for the rebuilt [Let_cont].
   ([leaves_by_free_statement]: the body leaves by no continuation
   that is not free in it, so the handler never runs.) A
   continuation that a trap action names is free
   (FlambdaNominalSpec.cont_free_in_expr); by the account above,
   Simplify's count leaves those uses out. So A REBUILT BODY IN
   WHICH THE CONTINUATION IS NAMED BY A TRAP ACTION ONLY IS NOT
   COVERED by this rule. *)
Definition rebuilt_let_cont_unused_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (e : expr) (k : continuation)
    (h : continuation_handler) (body : expr),
    code_closed body = true ->
    ~ cont_free_in_expr k body ->
    rebuilt_under good tenv after e (Let_cont_non_recursive k h body) ->
    rebuilt_under good tenv after e body.

(* ======================================================================== *)
(* A unit, from an environment that is not the empty one                    *)
(* ======================================================================== *)

(* [refines_from_unit_statement] at any environment under which the
   start of a unit is a start: the environment may know the symbols
   that the unit imports. The start is a premise. *)
Definition refines_from_start_unit_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop)
    (imports : list (symbol * import_class)) (tenv : Typing_env.t)
    (source target : expr) (valuation : env),
    starts good tenv (imports_statics imports) [] valuation ->
    numbers_in_range source = true ->
    expr_refines_from good tenv source target ->
    unit_refines imports source target.

(* What the imports of a unit bind the symbols to is valid
   (FlambdaClosuresSpec.statics_valid): what a unit imports holds no
   value. *)
Definition imports_statics_valid_statement : Prop :=
  ∀ imports : list (symbol * import_class),
    FlambdaClosuresSpec.statics_valid (imports_statics imports).

(* So, from the environment that knows nothing, the refinement of two
   units follows from the judgement with the property that the static
   environment is valid, with that of the tags and that of the
   range: the start of a unit has the three. *)
Definition refines_from_valid_unit_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (source target : expr),
    numbers_in_range source = true ->
    expr_refines_from
      (with_range
         (with_tags
            (fun (_ : Typing_env.t) (statics : static_env) (_ : env) =>
               FlambdaClosuresSpec.statics_valid statics)))
      Typing_env.create source target ->
    unit_refines imports source target.

(* The same without the range: the start of a unit has the two. *)
Definition refines_from_valid_tags_unit_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (source target : expr),
    numbers_in_range source = true ->
    expr_refines_from
      (with_tags
         (fun (_ : Typing_env.t) (statics : static_env) (_ : env) =>
            FlambdaClosuresSpec.statics_valid statics))
      Typing_env.create source target ->
    unit_refines imports source target.

(* A JUDGEMENT AT A PROPERTY IS ONE AT EVERY STRONGER PROPERTY: it is
   about fewer starts. So a term judged at a property with no range
   and a term judged at that property with the range are both judged
   at the second. *)
Definition expr_refines_from_stronger_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (source target : expr),
    (∀ (statics : static_env) (valuation : env),
      good' tenv statics valuation -> good tenv statics valuation) ->
    expr_refines_from good tenv source target ->
    expr_refines_from good' tenv source target.

Definition rebuilt_under_stronger_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (after : answers) (e e' : expr),
    (∀ (statics : static_env) (valuation : env),
      good' tenv statics valuation -> good tenv statics valuation) ->
    rebuilt_under good tenv after e e' ->
    rebuilt_under good' tenv after e e'.

(* THE WAY DOWN AT A STRONGER PROPERTY. The plain implication does
   not hold: the uses have to show the stronger property too. So
   that is a premise: at each use of the list, a start with [good],
   whose variables and static environment are in range, gives SOME
   start with [good'] from the same variables. (The valuation may
   change. The variables of a use are in range by [exits_shown], and
   the static environment of an exit by [exit_in_range_statement].) *)
Definition exits_shown_stronger_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (e : expr) (k : continuation)
    (metadata : handler_metadata) (uses : list (Typing_env.t * list simple)),
    (∀ (statics : static_env) (valuation : env),
      good' tenv statics valuation -> good tenv statics valuation) ->
    (∀ (use : Typing_env.t * list simple) (statics : static_env)
       (vars_use valuation : env),
      use ∈ uses ->
      starts good (fst use) statics vars_use valuation ->
      env_in_range vars_use ->
      statics_in_range statics ->
      ∃ valuation' : env, starts good' (fst use) statics vars_use valuation') ->
    exits_shown good tenv e k metadata uses ->
    exits_shown good' tenv e k metadata uses.

(* ======================================================================== *)
(* An [Apply_cont]: the answers at its own exits, and values mapped         *)
(* ======================================================================== *)

(* An [Apply_cont] is judged by the answers at the exits by its
   continuation only: answers that say the same there may be put for
   others ([rebuilt_answers_at_exits_statement], of an
   [Apply_cont]). *)
Definition apply_cont_answers_at_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after after' : answers) (ac : apply_cont) (e' : expr),
    (∀ (vars : env) (w : exit_world) (o : ending),
      exit_cont w = ac_continuation ac ->
      after' vars w o <-> after vars w o) ->
    rebuilt_under good tenv after (Apply_cont ac) e' ->
    rebuilt_under good tenv after' (Apply_cont ac) e'.

(* WHAT OF SIMPLIFY THE TWO FORMS BELOW ARE FOR. THE ACCOUNT WAS
   GIVEN TO THE WRITER OF THESE RULES, by the writer of the theorems
   about Simplify's [Apply_cont], with the files and the lines, in a
   text that asks for the two forms and states them; THE WRITER OF
   THESE RULES READ NONE OF THOSE LINES. By that account: where the
   parameters of a continuation are rewritten with some used as
   invariants AND THERE IS NO EXTRA PARAMETER, Simplify puts the
   arguments of those first, then those of the parameters used, and
   drops the others ([make_rewrite] of
   simplify/apply_cont_rewrite.ml, lines 155 to 240, with
   [partition_used], lines 89 to 102); and for a raise whose first
   argument, the exception, is a name that no name needs, Simplify
   puts a constant for that argument, the zero of the machine's
   width, and keeps the others ([patch_unused_exn_bucket] of
   simplify/simplify_common.ml, lines 386 to 413). NOT COVERED: a
   rewrite with extra parameters, whose arguments come between and
   after the others. That an entry of Simplify's upwards environment,
   or its accumulator, reads as one of these forms is not proved
   here. *)

(* The world of an exit with other values. *)
Definition world_with (vs : list value) (w : exit_world) : exit_world :=
  Exit_world (exit_cont w) vs (exit_statics w) (exit_heap w) (exit_reads w).

(* What [after] says, of an exit by [k], of that exit with its values
   mapped by [g]; and what it says of the other exits.
   [answers_dropping] is this with the values that a mask keeps. *)
Definition answers_mapped (k : continuation)
    (g : list value -> list value) (after : answers) : answers :=
  fun (vars : env) (w : exit_world) (o : ending) =>
    if Pos.eqb (exit_cont w) k
    then after vars (world_with (g (exit_values w)) w) o
    else after vars w o.

(* It keeps the three properties of answers. *)
Definition answers_mapped_avoid_statement : Prop :=
  ∀ (k k0 : continuation) (g : list value -> list value) (after : answers),
    answers_avoid k after -> answers_avoid k (answers_mapped k0 g after).

Definition answers_mapped_stable_statement : Prop :=
  ∀ (params : list variable) (k : continuation)
    (g : list value -> list value) (after : answers),
    answers_stable params after ->
    answers_stable params (answers_mapped k g after).

Definition answers_mapped_fail_any_statement : Prop :=
  ∀ (k : continuation) (g : list value -> list value) (after : answers),
    answers_fail_any after -> answers_fail_any (answers_mapped k g after).

(* THE LEAF. An application of [k]: a rebuilding of the application
   of [k] to arguments that have, from every start, the values of its
   own mapped by [g], is a rebuilding of it where the answers are
   those for the values mapped. The numbers of the new arguments are
   in range where those of the application are (a start of the
   judgement is in range). *)
Definition apply_cont_mapped_rebuilt_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (g : list value -> list value) (ac : apply_cont)
    (args' : list simple) (e' : expr),
    (∀ (statics : static_env) (vars valuation : env) (vs : list value),
      starts good tenv statics vars valuation ->
      eval_simples vars (ac_args ac) = Some vs ->
      eval_simples vars args' = Some (g vs)) ->
    (numbers_in_range (Apply_cont ac) = true ->
     numbers_in_range
       (Apply_cont
          (Apply_cont_expr (ac_continuation ac) args' (ac_trap_action ac)))
     = true) ->
    rebuilt_under good tenv after
      (Apply_cont
         (Apply_cont_expr (ac_continuation ac) args' (ac_trap_action ac)))
      e' ->
    rebuilt_under good tenv (answers_mapped (ac_continuation ac) g after)
      (Apply_cont ac) e'.

(* The values that a first mask keeps, then those that a second
   keeps. *)
Definition answers_reordered (k : continuation) (inv used : list bool)
    (after : answers) : answers :=
  answers_mapped k (fun vs : list value => keep inv vs ++ keep used vs) after.

(* The application with its arguments so reordered. *)
Definition apply_cont_reordered_rebuilt_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (ac : apply_cont) (inv used : list bool) (e' : expr),
    rebuilt_under good tenv after
      (Apply_cont
         (Apply_cont_expr (ac_continuation ac)
            (keep inv (ac_args ac) ++ keep used (ac_args ac))
            (ac_trap_action ac)))
      e' ->
    rebuilt_under good tenv
      (answers_reordered (ac_continuation ac) inv used after) (Apply_cont ac)
      e'.

(* The world of an exit with another first value. *)
Definition world_first (v : value) (w : exit_world) : exit_world :=
  Exit_world (exit_cont w) (v :: tl (exit_values w)) (exit_statics w)
    (exit_heap w) (exit_reads w).

(* What [after] says, of an exit by [k], of that exit with SOME first
   value; and what it says of the other exits. *)
Definition answers_first_free (k : continuation) (after : answers)
    : answers :=
  fun (vars : env) (w : exit_world) (o : ending) =>
    if Pos.eqb (exit_cont w) k
    then ∃ v : value, after vars (world_first v w) o
    else after vars w o.

(* It keeps the three properties of answers. *)
Definition answers_first_free_avoid_statement : Prop :=
  ∀ (k k0 : continuation) (after : answers),
    answers_avoid k after -> answers_avoid k (answers_first_free k0 after).

Definition answers_first_free_stable_statement : Prop :=
  ∀ (params : list variable) (k : continuation) (after : answers),
    answers_stable params after ->
    answers_stable params (answers_first_free k after).

Definition answers_first_free_fail_any_statement : Prop :=
  ∀ (k : continuation) (after : answers),
    answers_fail_any after -> answers_fail_any (answers_first_free k after).

(* THE FIRST ARGUMENT REPLACED BY A CONSTANT. An application of [k]
   with a constant for its first argument, and for the others any
   that have their values, is a rebuilding of the application, where
   [after] permits, at the exits by [k] whose first value is that
   constant, that the rebuilt term leaves so. (Where the first
   argument has no value the term goes wrong.) *)
Definition apply_cont_first_rebuilt_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (k : continuation) (a : simple) (c : const)
    (args args' : list simple) (action action' : option trap_action),
    Forall2 (simple_as good tenv) args args' ->
    (∀ (vars : env) (w : exit_world),
      exit_cont w = k ->
      after vars (world_first (Value_const c) w)
        (Leaves (world_first (Value_const c) w))) ->
    rebuilt_under good tenv (answers_first_free k after)
      (Apply_cont (Apply_cont_expr k (a :: args) action))
      (Apply_cont (Apply_cont_expr k (Const c :: args') action')).

(* ======================================================================== *)
(* What a list of outer places knew                                         *)
(* ======================================================================== *)

(* THE WAY DOWN WITH EVERY OUTER PLACE KEPT. The rules that give the
   handler of a [Let_cont] its start ask the exits of the body at
   [within good tenv vars] for EVERY [vars]
   ([let_cont_through_exits_shown_statement],
   [let_cont_rec_exits_shown_statement]): the exits seen from the
   start of the body. A way down that says the exits of each term at
   one property does not give that. One that says them at the
   property with ANY LIST of outer places kept does. With no place,
   that is the exits at the property. With the place of the term put
   in front of a list, it is what those rules ask, where they are
   used at the property with the list kept; and they may be, being
   of every property. Below: what the property is, the lists that it
   is kept for, and that it is kept where the rules above keep
   [within]. NOTHING HERE IS A NEW RULE OF A TERM.

   [within] once for each place of the list. The first pair of the
   list is the place put last: with [(outer, vars_outer)] in front
   of [outers], it is [within (within_all good outers) outer
   vars_outer]. *)
Fixpoint within_all (good : Typing_env.t -> static_env -> env -> Prop)
    (outers : list (Typing_env.t * env))
    : Typing_env.t -> static_env -> env -> Prop :=
  match outers with
  | [] => good
  | (outer, vars_outer) :: rest =>
    within (within_all good rest) outer vars_outer
  end.

(* The lists that the property is kept for, under [tenv]: each
   environment of the list is well formed, and [tenv] knows every
   variable that it knows, at any name mode. *)
Definition outers_known (tenv : Typing_env.t)
    (outers : list (Typing_env.t * env)) : Prop :=
  ∀ (outer : Typing_env.t) (vars_outer : env),
    (outer, vars_outer) ∈ outers ->
    typing_env_well_formed outer = true
    ∧ ∀ x : variable,
        Typing_env.mem None outer (Name_var x) = true ->
        Typing_env.mem None tenv (Name_var x) = true.

(* The two, stated so that no proof need unfold them. The order of
   the list does not matter to what the property says. *)
Definition within_all_nil_statement : Prop :=
  ∀ good : Typing_env.t -> static_env -> env -> Prop,
    within_all good [] = good.

Definition within_all_cons_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (outer : Typing_env.t)
    (vars_outer : env) (outers : list (Typing_env.t * env)),
    within_all good ((outer, vars_outer) :: outers)
    = within (within_all good outers) outer vars_outer.

Definition within_all_parts_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop)
    (outers : list (Typing_env.t * env)) (tenv : Typing_env.t)
    (statics : static_env) (valuation : env),
    within_all good outers tenv statics valuation
    <-> good tenv statics valuation
        ∧ ∀ (outer : Typing_env.t) (vars_outer : env),
            (outer, vars_outer) ∈ outers ->
            typing_env_satisfied_strictly statics valuation outer
            ∧ agrees_in_terms outer valuation vars_outer.

Definition outers_known_parts_statement : Prop :=
  ∀ (tenv : Typing_env.t) (outers : list (Typing_env.t * env)),
    outers_known tenv outers
    <-> ∀ (outer : Typing_env.t) (vars_outer : env),
          (outer, vars_outer) ∈ outers ->
          typing_env_well_formed outer = true
          ∧ ∀ x : variable,
              Typing_env.mem None outer (Name_var x) = true ->
              Typing_env.mem None tenv (Name_var x) = true.

(* THE LISTS. The list of no place; a list with one more place put in
   front, with any variables, if its environment is well formed and
   [tenv] knows every variable that it knows; so with the
   environment itself put in front, if it is well formed; and the
   same list under an environment that knows every variable that the
   first knows. *)
Definition outers_known_nil_statement : Prop :=
  ∀ tenv : Typing_env.t, outers_known tenv [].

Definition outers_known_cons_statement : Prop :=
  ∀ (tenv outer : Typing_env.t) (vars_outer : env)
    (outers : list (Typing_env.t * env)),
    typing_env_well_formed outer = true ->
    (∀ x : variable,
      Typing_env.mem None outer (Name_var x) = true ->
      Typing_env.mem None tenv (Name_var x) = true) ->
    outers_known tenv outers ->
    outers_known tenv ((outer, vars_outer) :: outers).

Definition outers_known_here_statement : Prop :=
  ∀ (tenv : Typing_env.t) (vars : env) (outers : list (Typing_env.t * env)),
    typing_env_well_formed tenv = true ->
    outers_known tenv outers ->
    outers_known tenv ((tenv, vars) :: outers).

Definition outers_known_more_statement : Prop :=
  ∀ (tenv tenv' : Typing_env.t) (outers : list (Typing_env.t * env)),
    (∀ x : variable,
      Typing_env.mem None tenv (Name_var x) = true ->
      Typing_env.mem None tenv' (Name_var x) = true) ->
    outers_known tenv outers ->
    outers_known tenv' outers.

(* THE PROPERTY IS KEPT, once for each place of the list. It follows
   a [Let] whose variable the environment does not know
   ([within_follows_statement]); ... *)
Definition within_all_follows_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (outers : list (Typing_env.t * env)) (tenv : Typing_env.t) (x : variable)
    (kind : flambda_kind) (d : named) (tenv' : Typing_env.t),
    outers_known tenv outers ->
    Typing_env.mem None tenv (Name_var x) = false ->
    good_follows good good' tenv x kind d tenv' ->
    good_follows (within_all good outers) (within_all good' outers) tenv x
      kind d tenv'.

(* ... it is kept where a variable is bound that the environment does
   not know ([within_defined_statement]); ... *)
Definition within_all_defined_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (outers : list (Typing_env.t * env)) (tenv tenv' : Typing_env.t)
    (statics : static_env) (valuation : env) (x : variable) (v : value),
    outers_known tenv outers ->
    Typing_env.mem None tenv (Name_var x) = false ->
    within_all good outers tenv statics valuation ->
    good' tenv' statics ((x, v) :: valuation) ->
    within_all good' outers tenv' statics ((x, v) :: valuation).

(* ... and where the valuation has become one that keeps what the
   environment knew ([within_extended_statement]): so at the answer
   of an equation or of a meet. *)
Definition within_all_extended_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (outers : list (Typing_env.t * env)) (tenv tenv' : Typing_env.t)
    (statics : static_env) (valuation valuation' : env),
    outers_known tenv outers ->
    extended_from tenv valuation valuation' ->
    within_all good outers tenv statics valuation ->
    good' tenv' statics valuation' ->
    within_all good' outers tenv' statics valuation'.

(* THE EXITS WITH EVERY LIST KEPT: what such a way down says of a
   term, for the uses of one continuation. *)
Definition exits_shown_all (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (e : expr) (k : continuation)
    (metadata : handler_metadata)
    (uses : list (Typing_env.t * list simple)) : Prop :=
  ∀ outers : list (Typing_env.t * env),
    outers_known tenv outers ->
    exits_shown (within_all good outers) tenv e k metadata uses.

(* It gives the exits at the property, ... *)
Definition exits_shown_all_here_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (e : expr) (k : continuation) (metadata : handler_metadata)
    (uses : list (Typing_env.t * list simple)),
    exits_shown_all good tenv e k metadata uses ->
    exits_shown good tenv e k metadata uses.

(* ... and, where the environment is well formed, what the rules of a
   [Let_cont] ask of the body: at the property with a list kept, the
   exits seen from every start of the body. *)
Definition exits_shown_all_within_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (e : expr) (k : continuation) (metadata : handler_metadata)
    (uses : list (Typing_env.t * list simple))
    (outers : list (Typing_env.t * env)),
    typing_env_well_formed tenv = true ->
    outers_known tenv outers ->
    exits_shown_all good tenv e k metadata uses ->
    ∀ vars : env,
      exits_shown (within (within_all good outers) tenv vars) tenv e k
        metadata uses.
