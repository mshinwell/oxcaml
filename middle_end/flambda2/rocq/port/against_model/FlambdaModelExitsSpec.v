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

(* The model's rules for Simplify's way down and way up on a term, and the
   lemmas that they use. They are about the model only; the proofs are in
   FlambdaModelExitsProofs.v. README.md explains the terms model, the way
   down and the way up, starts, in range and [exits_shown].

   A term run [alone] has no continuation bound around it, and it leaves
   where it applies a continuation that it does not bind. The judgements
   of the way down and the way up are about runs from starts in range
   ([start_in_range]) with closed static code. The way down,
   [exits_shown], says that each exit by [k] whose values have the kinds
   and subkinds of the parameters is among the recorded uses of [k]. The
   way up is [rebuilt_under]: [e'] ends only as the answers [after] permit
   at the exits of [e], unless [e] goes wrong. When both terms have closed
   code, a rebuilding at [answers_same] gives a refinement
   ([rebuilt_same_refines_statement]), and from the environment that knows
   nothing it gives [unit_refines], whose one premise on range is
   [numbers_in_range] of the source unit. By decision D23 the unit, not the
   machine, rules out the tags of blocks that are out of range.

   The sections give the rules for an [Apply_cont], a [Let], a [Switch], a
   non-recursive [Let_cont] (its handler kept, losing parameters, become one
   application, put at its one application, or gone) and a recursive
   [Let_cont], and the properties of valuations that the rules keep:
   [within], [within_all], [with_tags] and [with_range]. No rule defines a
   symbol; FlambdaModelLetStaticSpec.v has the rules for a [Let_static]. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaBindersSpec FlambdaRunUnderSpec
  FlambdaImportsSpec FlambdaNominalSpec FlambdaUnusedParamsSpec
  FlambdaWellFormedSpec FlambdaRangeSpec FlambdaForwardSpec.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvKindedSpec FlambdaTypingEnvRefinementSpec
  FlambdaSimplifyPassSpec FlambdaSimplifyPrimitivesSpec FlambdaMeetSpec.
From OxCamlFlambda2 Require FlambdaInlineSpec FlambdaClosuresSpec.
From SimplifyAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec.
Import ListNotations.

(* ======================================================================== *)
(* A term run alone, and where a run starts                                 *)
(* ======================================================================== *)

(* The state of a term run with no continuation bound: where it applies a
   continuation that it does not bind, the run exits. *)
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

(* At [good_always], a start for some valuation is strict satisfaction of
   [tenv] by the machine. *)
Definition starts_always_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env),
    (∃ valuation : env, starts good_always tenv statics vars valuation)
    <-> env_satisfies_strictly tenv statics vars.

(* Every number of the term, every value of the variables, the static
   environment and every cell of the heap are in range (FlambdaRangeSpec.v).
   It is [state_in_range] of the term run alone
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

(* A defining expression has run in range: the variables, the static
   environment and the heap where it ran, the value that it gave and the
   heap that it left are in range. Nothing is asked of the expression
   itself: from a start in range the defining expression of a [Let] is in
   range, and so is what it gives ([exec_prim_in_range_statement] for a
   primitive). *)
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

(* Under variables and statics in range, the tag of a block that a name
   holds satisfies [is_tag], whether a primitive made the block or a symbol
   is bound to it. *)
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

(* Each exit of the term by [k] whose values have the kinds and subkinds
   that [metadata] gives the parameters is one of the uses recorded for [k]:
   for some variables in range and some valuation, a run starts under the
   environment of the use, with the static environment of the exit, and the
   arguments of the use have the values of the exit. The machine applies a
   handler to no other values ([apply_cont_value]). The variables of the
   use need not be those of the machine where the term left; [within] ties
   the valuation to the place where [k] is bound. *)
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
   valuation is [good], satisfies [outer] strictly, and gives the variables
   that may occur in terms under [outer] the values of [vars_outer], the
   variables at that place. At this property [exits_shown] says that the
   valuation of a use satisfies the environment where the continuation is
   bound, which a join asks. *)
Definition within (good : Typing_env.t -> static_env -> env -> Prop)
    (outer : Typing_env.t) (vars_outer : env)
    : Typing_env.t -> static_env -> env -> Prop :=
  fun (tenv : Typing_env.t) (statics : static_env) (valuation : env) =>
    good tenv statics valuation
    ∧ typing_env_satisfied_strictly statics valuation outer
    ∧ agrees_in_terms outer valuation vars_outer.

(* Each exit of the term by [k], with values of the kinds and subkinds of
   [metadata], admits [target] for a handler with parameters [params]
   defined where the run started: with the parameters bound to the values
   of the exit, a run starts under [target], with the static environment of
   the exit and a valuation that is [good']. *)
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

(* One application admits [target] for a handler with parameters [params]
   put at the application: with the parameters bound, over the variables
   of the application, to the values of its arguments, which are assumed in
   range, a run starts under [target]. [application_admits]
   (FlambdaSimplifyPassSpec.v) is this at [good_always], without the
   conditions on subkinds and range. *)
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
(* CR-someday mshinwell: [answers_same] asks the same world, static
   environment included, so a rebuilt term that binds other statics than
   the term where it leaves (code rewritten, a constant lifted) is not a
   rebuilding at [answers_same]. *)
Definition answers_same : answers :=
  fun (_ : env) (w : exit_world) (o : ending) => o = Leaves w.

(* [after], but for the exits by [k], where the rebuilt term leaves as
   the term does. *)
Definition answers_same_at (k : continuation) (after : answers) : answers :=
  fun (vars : env) (w : exit_world) (o : ending) =>
    if Pos.eqb (exit_cont w) k then o = Leaves w else after vars w o.

(* [e'] is a right rebuilding of [e] under [tenv], where the continuations
   that [e] does not bind have become what [after] says. Run alone from a
   start under [tenv] in range and with closed static code, [e'] ends only
   as [after] permits at an exit of [e], unless [e] goes wrong; and where
   [e] exits and [after] gives the exit some answer but does not permit
   [Fails] there, [e'] ends. A caller means [after] to be what the term
   around does after the exit, but no definition asks that: the judgement
   holds of any [after]. *)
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

(* [target] refines [source] from every continuation environment, at the
   starts under [tenv] in range and with closed static code. *)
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

(* At [good_always] it is [expr_refines_under]
   (FlambdaTypingEnvRefinementSpec.v), at the states in range and with
   closed static code. *)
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

(* If the code of both terms is closed and [e'] is a rebuilding of [e] at
   [answers_same], [e'] refines [e] from every continuation environment. *)
Definition rebuilt_same_refines_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (e e' : expr),
    code_closed e = true ->
    code_closed e' = true ->
    rebuilt_under good tenv answers_same e e' ->
    expr_refines_from good tenv e e'.

(* From the environment that knows nothing, the judgement gives the
   refinement of two units that import the same symbols, each run on its
   own, if the start of a unit has [good] and the numbers of the source are
   in range. The static environment of the imports binds no code and binds
   the symbols to values in range. At [good_always] the start needs no
   premise ([refines_from_always_unit_statement]). *)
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
   arguments and the static environment that it started with, so each of
   its exits admits what its application admits ([application_admits]),
   at [good_always] for the valuation of the handler. *)
Definition apply_cont_exits_admit_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (ac : apply_cont) (params : list variable) (metadata : handler_metadata)
    (target : Typing_env.t),
    application_admits params metadata tenv (ac_args ac) target ->
    exits_admit good good_always tenv (Apply_cont ac) (ac_continuation ac)
      params metadata target.

(* An [Apply_cont] whose arguments have values leaves at once, with those
   values and the static environment, heap and record that it started
   with. So a term is a rebuilding of it if, run alone from there, it
   leaves with every exit world that [after] permits at that exit, and
   every ending that it has is permitted. *)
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

(* The [Apply_cont] kept: [after] says of the exits by its continuation
   that the rebuilt term leaves as the term does. *)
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
   only where it permits every ending there; elsewhere the [Let_cont] of
   [k] would catch an exit that is not for it. *)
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

(* [answers_same] has the two properties, and [answers_same_at] keeps
   them. *)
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

(* The way up. If the body is rebuilt with its exits by [k] left as they
   are, and the handler under an environment that each exit of the body by
   [k] admits, with a property [good'] of its own, the [Let_cont] of the
   two is a rebuilding of the [Let_cont]. The statement assumes closed code
   in both bodies, [answers_avoid] for [k] and [answers_stable] for
   [params]. *)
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

(* The way down. The exits of the [Let_cont] by [k0] are among those of
   the body and those of the handler, which starts where the body leaves by
   [k]. One property [good] is kept throughout; at [within] it gives the
   exits seen from an outer place. *)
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

(* The term goes wrong from every start under [tenv] in range and with
   closed static code. *)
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

(* The environment [tenv'] follows a [Let]: from a start under [tenv]
   where the defining expression has run in range to a value of the kind of
   the [Let], a run starts under [tenv'], with the variable bound to that
   value and a valuation that is [good']. *)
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
   [tenv] where [d] has run in range to a value of [kind], [d'] runs to the
   same value, heap and record. Where [d] has no value or gives a value of
   another kind, the [Let] goes wrong, and nothing is asked. *)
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

(* The canonical element of a [Simple] does as the [Simple] does
   ([let_simple_canonical_statement], FlambdaTypingEnvRefinementSpec.v). *)
Definition named_as_canonical_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (kind : flambda_kind) (s canonical : simple),
    canonical_in_terms tenv s canonical ->
    named_as good tenv kind (Simple s) (Simple canonical).

(* The way up, the [Let] kept. Its defining expression becomes one that
   does as it does, and its body is rebuilt under an environment that
   follows the [Let]; [after] says the same with the variable bound. *)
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
   variable, and [d'], what the defining expression has become, changes no
   heap ([named_changes_heap]); [d'] may be [d] ([named_as_same_statement]).
   Simplify's own test before it removes a [Let] is another one
   (simplify/simplify_let_expr.ml, lines 160 to 205). *)
Definition let_rebuilt_unused_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv tenv' : Typing_env.t) (after : answers) (x : variable)
    (kind : flambda_kind) (d d' : named) (body body' : expr),
    named_as good tenv kind d d' ->
    (* CR-someday mshinwell: This premise excludes heap primitives in the
       rebuilt defining expression [d']. For one that allocates,
       [unused_let_up_to_locations_statement]
       (FlambdaUpToLocationsMachineSpec.v) is stated under refinement up to
       locations instead (decision D40). *)
    named_changes_heap d' = false ->
    ~ var_free_in_expr x body' ->
    let_starts good good' tenv x kind d tenv' ->
    answers_stable [x] after ->
    rebuilt_under good' tenv' after body body' ->
    rebuilt_under good tenv after (Let x kind d body) body'.

(* The way down. The exits of a [Let] are those of its body, which starts
   under an environment that follows the [Let]. One property [good] is kept
   throughout. *)
Definition let_exits_shown_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv tenv' : Typing_env.t) (x : variable) (kind : flambda_kind)
    (d : named) (body : expr) (k : continuation) (metadata : handler_metadata)
    (uses : list (Typing_env.t * list simple)),
    let_starts good good tenv x kind d tenv' ->
    exits_shown good tenv' body k metadata uses ->
    exits_shown good tenv (Let x kind d body) k metadata uses.

(* A [Let] whose defining expression, from no start under [tenv], runs in
   range to a value of the kind of the [Let] goes wrong from every
   start. *)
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

(* [good'] follows a [Let]: where a start under [tenv] has [good] and the
   defining expression has run in range to a value of the kind, [good']
   holds of [tenv'] and the valuation of the start with the variable bound
   to that value. The three statements of FlambdaTypingEnvRefinementSpec.v
   about a [Let] are given below in this form. The run may be what gives
   [good'], as for [Get_tag] below. *)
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

(* If [good'] follows [good] across a [Let], [within] added to both keeps
   this when the outer environment is well formed and does not bind the
   variable. *)
Definition within_follows_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (outer : Typing_env.t) (vars_outer : env) (tenv : Typing_env.t)
    (x : variable) (kind : flambda_kind) (d : named) (tenv' : Typing_env.t),
    typing_env_well_formed outer = true ->
    Typing_env.mem None outer (Name_var x) = false ->
    good_follows good good' tenv x kind d tenv' ->
    good_follows (within good outer vars_outer) (within good' outer vars_outer)
      tenv x kind d tenv'.

(* A [Let] whose variable is defined at the kind that the [Let] gives
   ([let_declared_refines_under_statement], which here covers
   [let_refines_under_statement], since the value is of that kind). *)
Definition let_starts_declared_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x : variable) (kind : flambda_kind) (d : named),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var x) = false ->
    good_follows good good' tenv x kind d
      (Typing_env.add_variable_definition tenv x kind Name_mode.normal) ->
    let_starts good good' tenv x kind d
      (Typing_env.add_variable_definition tenv x kind Name_mode.normal).

(* The variable defined with a type that every value of the defining
   expression has, at the kind of the type
   ([let_typed_refines_under_statement]). The statement assumes that the
   free variables of the type are in scope in terms where the [Let] is. *)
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

(* The variable bound to a [Simple] and made equal to it: it is defined at
   the kind of the [Simple] in [tenv], and the aliases record that the two
   are equal ([let_simple_refines_under_statement]). *)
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

(* The [Simple] [s'] evaluates as [s] does from every start under [tenv],
   including when neither has a value. *)
Definition simple_as (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (s s' : simple) : Prop :=
  ∀ (statics : static_env) (vars valuation : env),
    starts good tenv statics vars valuation ->
    eval_simple vars s' = eval_simple vars s.

Definition simple_as_same_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (s : simple),
    simple_as good tenv s s.

(* A [Simple] and its canonical element under [tenv]. *)
Definition simple_as_canonical_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (s canonical : simple),
    canonical_in_terms tenv s canonical -> simple_as good tenv s canonical.

(* The environment [tenv'] follows a [Switch] into its arm for [d]: from
   a start under [tenv] where the scrutinee has the value [d], a run starts
   under [tenv'] with the same variables and a valuation that is [good']. *)
Definition arm_starts (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (scrutinee : simple) (d : Z) (tenv' : Typing_env.t)
    : Prop :=
  ∀ (statics : static_env) (vars valuation : env),
    starts good tenv statics vars valuation ->
    eval_simple vars scrutinee = Some (Value_const (Naked_immediate d)) ->
    ∃ valuation' : env, starts good' tenv' statics vars valuation'.

(* The arm for [d] is not taken: from no start under [tenv] does the
   scrutinee have the value [d]. Simplify removes an arm where the meet of
   the type of the scrutinee with the discriminant is bottom
   (simplify/simplify_switch_expr.ml, lines 1047 to 1055). *)
Definition arm_not_taken (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (scrutinee : simple) (d : Z) : Prop :=
  ∀ (statics : static_env) (vars valuation : env),
    starts good tenv statics vars valuation ->
    eval_simple vars scrutinee <> Some (Value_const (Naked_immediate d)).

(* Both may be shown of a [Simple] that has the value of the scrutinee,
   such as its canonical element. *)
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

(* The way down. An exit of a [Switch] is an exit of the arm taken. So if
   each arm for a discriminant is not taken, or has its exits by [k] shown,
   under an environment that follows the [Switch] into it, by uses that are
   all in the list, in any order, the exits of the [Switch] are shown. *)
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

(* The way up, the [Switch] kept, its scrutinee replaced by a [Simple]
   that has its value. Each arm is not taken, or is rebuilt, under an
   environment that follows the [Switch] into it, to what the rebuilt
   [Switch] is for that discriminant: its arm, or [Invalid] if the arm has
   gone. *)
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

(* A [Switch] none of whose arms is taken goes wrong from every start;
   [wrong_rebuilt_statement] and [wrong_exits_shown_statement] then
   apply. *)
Definition switch_wrong_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (scrutinee : simple) (arms : list (Z * apply_cont)),
    (∀ (d : Z) (ac : apply_cont),
      find_arm d arms = Some ac -> arm_not_taken good tenv scrutinee d) ->
    goes_wrong_from good tenv (Switch scrutinee arms).

(* The way up, the [Switch] become one term [e']: [e'] is a rebuilding of
   each arm that may be taken, under an environment that follows the
   [Switch] into it. Simplify does this where one arm is left, or where the
   arms left do the same. *)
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

(* A [Switch] whose scrutinee has the value of a constant is its arm for
   that constant, on the way up and on the way down
   ([switch_known_statement], FlambdaTypingEnvRefinementSpec.v, which has
   the premise of [simple_as_canonical_statement]). *)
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

(* An arm for a discriminant other than that constant is not taken. *)
Definition arm_not_taken_known_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (scrutinee : simple) (i d : Z),
    simple_as good tenv scrutinee (Const (Naked_immediate i)) ->
    d <> i ->
    arm_not_taken good tenv scrutinee d.

(* Two environments of an arm are [tenv] itself, ... *)
Definition arm_starts_same_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (scrutinee : simple) (d : Z),
    arm_starts good good tenv scrutinee d tenv.

(* ... and [tenv] with a [Simple] that has the value of the scrutinee made
   equal to the discriminant, if its variable may occur in terms and the
   property is kept ([arm_env], FlambdaSimplifyPassSpec.v, where the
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
   ([keep_all_or], FlambdaUnusedParamsSpec.v). *)
Definition world_kept (mask : option (list bool)) (w : exit_world)
    : exit_world :=
  Exit_world (exit_cont w) (keep_all_or mask (exit_values w)) (exit_statics w)
    (exit_heap w) (exit_reads w).

(* What [after] says of an exit by [k] with the values that the mask
   keeps, and of the other exits as they are. At [answers_same_at] of [k],
   the rebuilt term leaves by [k] with the values kept. *)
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

(* It keeps [answers_avoid] and [answers_stable]. *)
Definition answers_dropping_avoid_statement : Prop :=
  ∀ (k k0 : continuation) (mask : option (list bool)) (after : answers),
    answers_avoid k after -> answers_avoid k (answers_dropping k0 mask after).

Definition answers_dropping_stable_statement : Prop :=
  ∀ (params : list variable) (k : continuation) (mask : option (list bool))
    (after : answers),
    answers_stable params after ->
    answers_stable params (answers_dropping k mask after).

(* An application of [k]: a rebuilding of the application with the
   arguments that the mask keeps is a rebuilding of the application, at the
   answers for the values kept. That application is [drop_args]
   (FlambdaUnusedParamsSpec.v), and it is a rebuilding of itself at
   [answers_same_at] of [k] ([apply_cont_rebuilt_same_statement]). *)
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

(* The way up. As [let_cont_rebuilt_statement], but the rebuilt handler
   has the parameters that the mask keeps, with their kinds, and does not
   use a parameter that goes ([mask_fits], [metadata_kept],
   FlambdaModelParamsDroppedSpec.v). The body is rebuilt with its exits by
   [k] become exits by [k] with the values kept. The handler is rebuilt
   under an environment that each exit of the body by [k] admits, with all
   its parameters. *)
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

(* [good] with [tags_of_blocks] (FlambdaModelTagsSpec.v): no name under a
   [Get_tag] relation of the environment holds an immediate. The claims
   about the compiler's meet are stated over such valuations. *)
Definition with_tags (good : Typing_env.t -> static_env -> env -> Prop)
    : Typing_env.t -> static_env -> env -> Prop :=
  fun (tenv : Typing_env.t) (statics : static_env) (valuation : env) =>
    good tenv statics valuation ∧ tags_of_blocks valuation tenv.

(* What the property gives. Where the environment gives a name that has a
   value the type that says it is the tag of [m], a valuation that
   satisfies the environment strictly and has the property gives [m] a
   block of that tag, and the tag satisfies [is_tag] ([relation_holds],
   FlambdaTypeMeaningSpec.v). *)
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

(* The environment that knows nothing has no relation, so the refinement
   of two units follows from the judgement at [with_tags]. *)
Definition tags_create_statement : Prop :=
  ∀ valuation : env, tags_of_blocks valuation Typing_env.create.

Definition refines_from_tags_unit_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (source target : expr),
    numbers_in_range source = true ->
    expr_refines_from (with_tags good_always) Typing_env.create source target
    -> unit_refines imports source target.

(* A variable defined in a well-formed environment keeps the property,
   whatever value it is bound to, since it is under no relation. *)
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

(* The run of [Get_tag] gives the property: the primitive has no value on
   an immediate, so where it has run on a [Simple] whose variable may occur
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

(* The three ways of a [Let]. [with_tags] follows the [Let] with the other
   property where the variable is defined at the kind of the [Let], ... *)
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

(* The [Let] of [Get_tag] on a name [n], with the type that says that its
   variable is the tag of [n] ([get_tag_for_block]): the run gives the
   property of the new relation. That the value has that type is
   [get_tag_relation_type_statement] (FlambdaSimplifyPrimitivesSpec.v),
   which assumes that the tag of the block satisfies [is_tag]. *)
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

(* The rule of the [Let] of [Get_tag]: the environment with the relation
   follows it, with [with_tags]. The statement assumes that [n] holds no
   location at a start. That the tag of the block satisfies [is_tag] comes
   from the start in range ([block_tag_in_range_statement]). *)
Definition let_starts_get_tag_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x : variable) (kind : flambda_kind) (n : name),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var x) = false ->
    (∀ y : variable, n = Name_var y -> in_scope_in_terms tenv y) ->
    (* CR-someday mshinwell: This premise leaves out a match on a block that
       has an identity (a constructor with a mutable field, a unique block).
       Such a block is a location of the heap, [Get_tag] has a value on it,
       and neither the relation nor the type of a variant holds of a
       location. *)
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
(* What a start is, and a start under an environment that is not named      *)
(* ======================================================================== *)

(* What a start is, stated so that no proof need unfold [starts]. *)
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

(* [within] and [with_tags], stated in the same way. *)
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

(* A start with [good] is a start with any [good'] that follows from
   [good] there. *)
Definition starts_weaker_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (statics : static_env) (vars valuation : env),
    (good tenv statics valuation -> good' tenv statics valuation) ->
    starts good tenv statics vars valuation ->
    starts good' tenv statics vars valuation.

(* A variable is defined, and the machine binds it to a value of its kind:
   a run starts with the valuation that binds the variable to that value.
   This is the first step of [let_starts_declared_statement], with the
   valuation given. *)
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

(* An environment that is not named. The rules above give a start under
   an environment that they name. Of the environment that the compiler
   answers for an equation or a meet, what is known may be only what the
   answer means ([extended_from], FlambdaMeetSpec.v): the same [Simple]s may
   occur in terms, and the valuation has become one that satisfies the new
   environment strictly and keeps the values of the variables that the old
   one knew. The statements below make a start of that. *)

(* If the same [Simple]s may occur in terms under two environments, so may
   the same variables. *)
Definition terms_kept_in_scope_statement : Prop :=
  ∀ tenv tenv' : Typing_env.t,
    (∀ s : simple,
      Typing_env.mem_simple (Some Name_mode.normal) tenv' s
      = Typing_env.mem_simple (Some Name_mode.normal) tenv s) ->
    ∀ x : variable, in_scope_in_terms tenv' x <-> in_scope_in_terms tenv x.

(* The same variables of the machine under another environment: no new
   variable may occur in terms, and the valuation has become one that keeps
   what the first environment knew and satisfies the second strictly. *)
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

(* The same for an arm of a [Switch]. *)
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

(* A [Let], with nothing asked of the environment after it but this: the
   variables that may occur in terms under it could occur before or are the
   variable of the [Let]; and where the defining expression has run in
   range to a value of the kind, some valuation keeps the values of the
   other variables that could occur in terms, gives the variable of the [Let]
   that value, satisfies the environment strictly and is [good']. *)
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
   defined, at any kind: the same [Simple]s may occur in terms as after the
   definition, and the valuation keeps what the environment knew after the
   definition, with the variable bound to the value. Where the value is of
   the kind, [starts_defined_statement] gives that valuation. *)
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

(* Another defining expression: what follows the [Let] of [d'] follows the
   [Let] of [d], where [d'] does as [d] does ([named_as]). So a rule for a
   [Simple] serves for a primitive known to be that [Simple]. *)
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

(* [within] is kept where a variable that the outer environment does not
   bind is bound, under any environment, ... *)
Definition within_defined_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (outer : Typing_env.t) (vars_outer : env) (tenv tenv' : Typing_env.t)
    (statics : static_env) (valuation : env) (x : variable) (v : value),
    typing_env_well_formed outer = true ->
    Typing_env.mem None outer (Name_var x) = false ->
    within good outer vars_outer tenv statics valuation ->
    good' tenv' statics ((x, v) :: valuation) ->
    within good' outer vars_outer tenv' statics ((x, v) :: valuation).

(* ... and where the valuation has become one that keeps what [tenv] knew,
   if [tenv] knows every variable that the outer environment knows, at any
   name mode. An environment of which only the [Simple]s that may occur in
   terms are known need not: the outer one may know a variable that occurs
   in types only. *)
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

(* For a non-recursive [Let_cont], Simplify handles a single inlinable use
   separately. Otherwise, if a non-exception handler is rebuilt to one
   [Apply_cont] with no trap action, Simplify records a shortcut
   (simplify/simplify_let_cont_expr.ml, lines 723 to 746 and 762 to 767).
   The rule for a direct application substitutes its arguments for the
   parameters of the rebuilt handler ([forwarded_keeping],
   FlambdaForwardSpec.v). These rules remove the
   [Let_cont] where no use remains. The application [target] below is that
   of the rebuilt handler. The machine does not execute trap actions, so
   nothing is asked of them. *)

(* [after], but at the exits by [k] the rebuilt term ends as [target] does
   with the parameters bound to the values of the exit: it leaves by the
   continuation of [target] with the values of its arguments, or goes wrong
   where one of them has no value. *)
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

(* It keeps [answers_avoid] for a continuation that [target] does not
   apply, and [answers_stable] for variables that are not arguments of
   [target]. *)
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

(* The use: an application of [k] is rebuilt to the application of the
   handler with arguments put for the parameters, any that have the values
   of its own ([simple_as]). The two lists of arguments correspond one to
   one; neither need have the length of [params]. *)
Definition apply_cont_forwarded_rebuilt_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (k : continuation) (params : list variable)
    (target : apply_cont) (args args' : list simple)
    (action action' : option trap_action),
    Forall2 (simple_as good tenv) args args' ->
    rebuilt_under good tenv (answers_forwarded k params target after)
      (Apply_cont (Apply_cont_expr k args action))
      (Apply_cont (forwarded_keeping action' params args' target)).

(* The [Let_cont] gone. If the body is rebuilt with its exits by [k]
   forwarded, and the handler is rebuilt to the application under an
   environment that each exit of the body by [k] admits, the rebuilt body
   is a rebuilding of the [Let_cont]. The statement assumes that the
   parameters are distinct, so that binding them one after the other puts
   the arguments for them. *)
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

(* A rebuilding stays one where the rebuilt term is replaced by another
   that ends as it does from every start of the judgement. *)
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

(* The static environment is in range ([statics_in_range]), and the
   valuation gives every variable that the environment knows, at any name
   mode, a value in range. A valuation also gives values to variables that
   exist only in types, which the machine does not bind. The condition
   of the join, [run_with_values] (FlambdaJoinInTermsSpec.v), is different:
   this gives two of its parts, that the known variables have values and
   that their blocks have tags in range, and asks more of numbers; it does
   not give that the static environment is valid ([statics_valid]). *)
Definition known_in_range (tenv : Typing_env.t) (statics : static_env)
    (valuation : env) : Prop :=
  statics_in_range statics
  ∧ ∀ x : variable,
      Typing_env.mem None tenv (Name_var x) = true ->
      ∃ v : value, lookup x valuation = Some v ∧ value_in_range v = true.

(* [good] with [known_in_range]. *)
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

(* The environment that knows nothing knows no variable, and the imports
   of a unit bind the symbols to values in range; so the refinement of two
   units follows from the judgement at [with_range] of any property that
   the start of the unit has, ... *)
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

(* ... and at [with_range] over [with_tags] of [good_always]. *)
Definition refines_from_range_tags_unit_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (source target : expr),
    numbers_in_range source = true ->
    expr_refines_from (with_range (with_tags good_always)) Typing_env.create
      source target ->
    unit_refines imports source target.

(* A variable defined keeps [known_in_range] if it is bound to a value in
   range. *)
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

(* The valuation has become one that keeps what [tenv] knew, and [tenv']
   knows no variable that [tenv] did not. *)
Definition range_extended_statement : Prop :=
  ∀ (tenv tenv' : Typing_env.t) (statics : static_env)
    (valuation valuation' : env),
    (* CR-someday mshinwell: When a meet introduces a variable, the range of
       its new value needs a separate proof. *)
    (∀ x : variable,
      Typing_env.mem None tenv' (Name_var x) = true ->
      Typing_env.mem None tenv (Name_var x) = true) ->
    extended_from tenv valuation valuation' ->
    known_in_range tenv statics valuation ->
    known_in_range tenv' statics valuation'.

(* A [Let]: [with_range] follows the [Let] with the other property, under
   any environment that knows no variable but those known before and the
   variable of the [Let], since the defining expression has run in range
   ([named_run_in_range]). *)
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

(* The world of an exit of a run from a start in range is in range: its
   values, its static environment and its heap. So are the static
   environment at a use that [exits_shown] gives and the values to which
   the parameters of a handler are bound. *)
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

(* Where the continuation of a non-recursive [Let_cont] has a single
   inlinable application, Simplify simplifies the handler under the
   environment of that application, with the parameters defined there
   ([application_starts]), and puts the rebuilt handler where the
   application was, under a [Let] of each parameter to its argument. The
   [Let_cont] is gone, and no join is made. The term is made by
   [inline_linearly_used_continuation]
   (simplify/simplify_apply_cont_expr.ml, lines 20 to 70: no trap action,
   the [Let]s in the order of the parameters, none where the argument is
   the variable of the parameter) and [make_new_let_bindings]
   (simplify/expr_builder.ml, the first binding outermost). The machine
   does not execute trap actions, so nothing is asked of them. *)

(* The judgement looks at the answers only at the exits of the term from
   its starts, so answers may be replaced by others that say the same
   there. An exit of a term whose code is closed, run from closed static
   code, is by a continuation free in the term
   ([leaves_by_free_statement]). *)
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

(* A term whose code is closed, run from closed static code, leaves by no
   continuation that is not free in it. Both premises are needed:
   [cont_free_in_expr] does not look in the code that a [Let_static] binds,
   and the machine runs called code under its own two continuations only,
   so code that is not closed may leave by a continuation not free in the
   term. The proof uses [unused_let_cont_statement]
   (FlambdaUnusedBindingsSpec.v),
   which needs no premise on code. *)
Definition leaves_by_free_statement : Prop :=
  ∀ (e : expr) (vars : env) (statics : static_env) (hp : heap)
    (rd : read_record) (w : exit_world) (k : continuation),
    code_closed e = true ->
    static_code_closed statics ->
    ~ cont_free_in_expr k e ->
    exits_world (alone e vars statics hp rd) w ->
    exit_cont w <> k.

(* The variables under which the machine starts a handler with parameters
   [params], defined under [vars], on the values of an exit; [None] where
   the machine has no step, because the values are not of the kinds and
   subkinds that the handler gives or not of the number of its
   parameters. *)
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

(* [after], but at the exits by [k] the rebuilt term ends as [after]
   permits where the handler, defined under [vars] and started by the
   machine on the values of the exit, leaves. Any ending is permitted where
   the handler goes wrong or the machine has no step to it, since the
   [Let_cont] goes wrong there. Any ending is also permitted unless the
   numbers of the handler are in range and the static code at the exit is
   closed; the rule of the [Let_cont] has both from its start. *)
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

(* It keeps [answers_avoid] for a continuation not free in a handler whose
   code is closed, and [answers_stable] for variables that are not free in the
   handler with its parameters. *)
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

(* The use. The handler is rebuilt under an environment that the
   application starts ([application_starts]). A term that ends as the
   rebuilt handler does, from the variables of the application with the
   parameters bound to the values of the arguments, is a rebuilding of the
   application. *)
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

(* A term of the form [let_params] (FlambdaInlineSpec.v) over the
   parameters that a mask keeps: the rebuilt handler under a [Let] of each
   such parameter to its argument, the first outermost, at the kind that
   the handler gives the parameter. The arguments are any that have the
   values of those of the application ([simple_as]). The statement assumes
   [mask_fits] of the rebuilt handler and that no parameter is free in an
   argument. With the mask that keeps all, it is the term of
   [inline_linearly_used_continuation] where no argument is the variable of
   its own parameter; the next statement is for the other case. *)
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
      (FlambdaInlineSpec.let_params (keep_all_or mask params)
         (keep_all_or mask (hm_params_kinds metadata))
         (keep_all_or mask args') handler').

(* The term of [inline_linearly_used_continuation] as that function is
   written: a [Let] of each parameter to its argument in the order of the
   parameters, and none where the argument is the variable of that
   parameter. A mask says which parameters have a [Let]. The statement
   assumes that a parameter with none is its own argument or is not free in
   the rebuilt handler, that the parameters are distinct, that the mask has
   an entry for each, and that no parameter with a [Let] is free in an
   argument with one. *)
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
      (FlambdaInlineSpec.let_params (keep mask params)
         (keep mask (hm_params_kinds metadata)) (keep mask args') handler').

(* The [Let_cont] gone: the body, rebuilt with its exits by [k] answered
   through the handler, is a rebuilding of the [Let_cont]. Nothing is asked
   of the handler here: it is rebuilt where [k] is applied. *)
Definition let_cont_through_rebuilt_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (k : continuation) (params : list variable)
    (metadata : handler_metadata) (handler body body' : expr),
    code_closed body = true ->
    rebuilt_under good tenv (answers_through k params metadata handler after)
      body body' ->
    rebuilt_under good tenv after
      (Let_cont_non_recursive k (Handler params metadata handler) body) body'.

(* The way down. The exits of the [Let_cont] are among the uses of its
   body and of its handler. The statement assumes that each exit of the
   body by [k], seen from any outer place, is the one use of [tenv_use] and
   [args]; the exits of the handler are shown from the start that this
   application gives ([application_starts]). The machine starts the handler
   under the variables of the [Let_cont]; the two agree on what the handler
   uses, since the valuation of the use keeps what the place of the
   [Let_cont] knew ([within]) and each variable free in the handler, but
   its parameters, may occur in terms at both places. *)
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

(* The handlers of a recursive [Let_cont] are in scope in its body and in
   one another. Run alone, it is its body run alone and then, where that
   leaves by a continuation of the group, the handler of that continuation
   run alone on the values of the exit, with its parameters bound over the
   variables of the [Let_cont], and so on until a handler leaves by a
   continuation outside the group. A group of which a handler binds
   something static goes wrong at once ([step], FlambdaSemanticsStepSpec.v).
   Of two handlers of one name the machine and the rules take the first,
   the one that [lookup] finds.

   The rules are for the recursive case of the [Let_cont] of Simplify
   (simplify/simplify_let_cont_expr.ml, lines 1476 and 1754). A rule is
   given [target], which gives each continuation of the group one
   environment or none. A handler that has an environment is rebuilt under
   it. A handler may have none only where no entry that the rules count
   reaches it ([entries_admit]), and then no rebuilding is asked of it. The
   model has no invariant parameters of a group: each handler lists all its
   parameters, and where an environment says more of a parameter than its
   kind, whoever shows [entries_admit] must show it at every entry that
   [entries_admit] counts. *)

(* [after], but for the exits by the continuations [ks], where the
   rebuilt term leaves as the term does. *)
Definition answers_same_among (ks : list continuation) (after : answers)
    : answers :=
  fun (vars : env) (w : exit_world) (o : ending) =>
    if among (exit_cont w) ks then o = Leaves w else after vars w o.

(* It keeps [answers_avoid] and [answers_stable]. *)
Definition answers_same_among_avoid_statement : Prop :=
  ∀ (k : continuation) (ks : list continuation) (after : answers),
    answers_avoid k after -> answers_avoid k (answers_same_among ks after).

Definition answers_same_among_stable_statement : Prop :=
  ∀ (params : list variable) (ks : list continuation) (after : answers),
    answers_stable params after ->
    answers_stable params (answers_same_among ks after).

(* Each exit of the term by [k], with values of the kinds and subkinds of
   the handler and in the number of its parameters, admits [target] for a
   handler with parameters [params] defined outside the term, under variables
   [def_vars], over which the term runs with the variables [bound] bound to
   any values: with the parameters bound over [def_vars] to the values of
   the exit, a run starts under [target]. Where [target] is [None], the term
   has no such exit. [good] is given the variables of the place of the
   definition; [within] of an outer environment is such a property. With no
   variable bound it is as [exits_admit]. *)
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

(* ... and at [None], from a way down that records no use of [k]. *)
Definition exits_admit_outside_none_statement : Prop :=
  ∀ (good : env -> Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (bound : list variable) (e : expr)
    (k : continuation) (params : list variable) (metadata : handler_metadata),
    (∀ def_vars : env, exits_shown (good def_vars) tenv e k metadata []) ->
    exits_admit_outside good tenv bound e k params metadata None.

(* [target] gives a continuation of the group the environment of its
   handler, or none. Each entry into a handler starts a run under the
   environment of that handler, with a valuation that keeps what the place
   of the [Let_cont] knew ([within]): an entry from the body, under the
   environment of the [Let_cont], and one from a handler that has an
   environment, under it with its parameters bound. Where a handler has
   none there is no such entry into it. *)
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

(* Each handler of the group that has an environment has, in the rebuilt
   group, a handler of the same continuation with the same parameters and
   metadata, which is a rebuilding of it under that environment. Of a
   handler that has no environment this asks nothing. *)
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
   continuation, parameters and metadata at each place, and the second
   handler a rebuilding of the first where the continuation has an
   environment. Then the handlers are rebuilt, and the second group binds
   no continuation that the first does not. *)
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

(* The way up. If the body is rebuilt with the exits by the continuations
   of the group left as they are, each handler that has an environment is
   rebuilt under it ([handlers_rebuilt]), and every entry into a handler
   starts a run under the environment of that handler ([entries_admit]),
   the rebuilt group around the rebuilt body is a rebuilding of the
   [Let_cont]. The statement also assumes that the code of both terms is
   closed, that the rebuilt handlers bind nothing static if the handlers
   bind nothing static, that the rebuilt group binds no continuation that
   the group does not, that the answers avoid each continuation that the
   rebuilt group binds, and [answers_stable] of the parameters of each
   handler that has an environment. *)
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

(* The way down. The exits of the [Let_cont] are among one list of uses
   that shows the exits of the body and those of each handler that has an
   environment, the handler started under that environment with a
   valuation that keeps what the place of the [Let_cont] knew. *)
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

(* These rules are for a continuation that is unreachable on the way up.
   Simplify records a continuation as unreachable where the handler of a
   non-recursive [Let_cont] has been rebuilt to [Invalid], though not for
   every such handler (simplify/simplify_let_cont_expr.ml, lines 748 to
   751 and 762 to 765, with simplify/rebuilt_expr.ml, lines 86 to 93, and
   simplify/env/upwards_env.ml, lines 136 to 137). The way up of a
   [Switch] then drops an arm that applies it
   (simplify/simplify_switch_expr.ml, lines 102 to 108, 132 and 143 to
   146), and where one [Apply_cont] is left the [Switch] becomes it
   (simplify/expr_builder.ml, lines 464 to 491). So a [Switch] may be
   rebuilt to its arm for 0 where its other arm, for 1, applies the
   unreachable continuation; from a start where the scrutinee is 1, the
   term leaves by that continuation and the rebuilt term by another. At
   an exit by an unreachable continuation the answers therefore permit
   every ending ([answers_any_at]); [let_cont_invalid_rebuilt_statement]
   says when a continuation may be taken as unreachable. *)

(* A third property of answers, beside [answers_avoid] and
   [answers_stable]: where they permit [Fails] at an exit, they permit
   every ending there. It is a premise of the rules that need it. The
   answers of the top have it, since [answers_same] never permits [Fails].
   The forms of answers here keep it, except [answers_forwarded], which
   permits only [Fails] where an argument of the forwarded application has
   no value; [answers_closed] makes answers that have it. *)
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

(* [answers_same] has the property, and the forms keep it. *)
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

(* [answers_closed] of any [after] has the property and keeps the other
   two; it permits what [after] permits, and it says what [after] says
   where [after] has the property; ... *)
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

(* ... and it is the least such answers: answers that permit what
   [after] permits and have the property permit what its closure
   permits. *)
Definition answers_closed_least_statement : Prop :=
  ∀ after after' : answers,
    (∀ (vars : env) (w : exit_world) (o : ending),
      after vars w o -> after' vars w o) ->
    answers_fail_any after' ->
    ∀ (vars : env) (w : exit_world) (o : ending),
      answers_closed after vars w o -> after' vars w o.

(* Weaker answers. A rebuilding under [after] is one under [after'] if, at
   the exits of the term from the starts of the judgement, [after'] permits
   every ending that [after] permits, and gives an answer that does not
   permit [Fails] only where [after] gives one. *)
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

(* Where the answers permit every ending at the exits by the continuation
   of an [Apply_cont], any term is a rebuilding of it.
   [apply_cont_rebuilt_statement] does not give this: it asks that the
   rebuilt term leaves with every world that the answers permit. *)
Definition apply_cont_any_rebuilt_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (ac : apply_cont) (e' : expr),
    (∀ (vars : env) (w : exit_world) (o : ending),
      exit_cont w = ac_continuation ac -> after vars w o) ->
    rebuilt_under good tenv after (Apply_cont ac) e'.

(* The [Let_cont] gone. If the handler of a non-recursive [Let_cont] is
   rebuilt to [Invalid] under an environment that each exit of the body by
   [k] admits, the body, rebuilt with every ending permitted at its exits
   by [k], is a rebuilding of the [Let_cont]. The statement also assumes
   that the code of the body is closed, and that the answers have
   [answers_fail_any] and [answers_stable] of the parameters. The way down
   is [let_cont_exits_shown_statement]. *)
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

(* [let_cont_forwarded_rebuilt_statement] with the body rebuilt under the
   closure of the forwarded answers, and with [answers_fail_any] of
   [after], so that the rules that need that property apply to the body. A
   rebuilding under [answers_forwarded] is one under its closure
   ([rebuilt_closed_statement]), so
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

(* For a [Let_cont] that stays, the answers of the body above,
   [answers_dropping] over [answers_same_at], say of every exit by [k] that
   the rebuilt term leaves by [k] with the values kept. A call that returns
   or raises to [k] leaves with values that it does not choose, and the
   machine lets code raise any number of values ([apply_cont_value],
   FlambdaSemanticsApplyContSpec.v); kept as it is, the call leaves with all of
   them. Where the handler of [k] does not accept the values of an exit,
   the [Let_cont] goes wrong there, so the answers of the body may permit
   every ending. [answers_kept_at] does, and elsewhere it says what the
   first form says. [rebuilt_kept_at_statement] lets the rules of an
   [Apply_cont] serve as they are, and [let_cont_kept_rebuilt_statement]
   is the rule of the [Let_cont] under it. *)

(* The handler with this metadata accepts the values of the exit: they
   have the kinds and subkinds that it gives its parameters. It is the test
   that the machine makes before it binds the parameters
   ([handler_start]). *)
Definition accepts (metadata : handler_metadata) (w : exit_world) : Prop :=
  map kind_of_value (exit_values w) = hm_params_kinds metadata
  ∧ values_of_subkinds (exit_statics w) (exit_values w)
      (hm_params_subkinds metadata)
    = true.

(* [after], but at the exits by [k]: where the handler accepts the
   values, the rebuilt term leaves by [k] with the values that the mask
   keeps; where it does not, every ending is permitted. *)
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

(* The form of a [Let_cont] that stays above permits no more than
   [answers_kept_at]. *)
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

(* The [Let_cont] that stays: [let_cont_dropping_rebuilt_statement], with
   all its premises, but with the body rebuilt under [answers_kept_at] at
   the metadata of the handler of the term. With no mask the rebuilt
   handler keeps its parameters. *)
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

(* These rules are for three results of a non-recursive [Let_cont] that is
   not made again, in simplify/simplify_let_cont_expr.ml. Where the
   continuation has no use on the way down, the handler is not simplified
   and the result is the rebuilt body ([simplify_handlers], at line 1590:
   lines 1617 to 1635). On the way up ([rebuild_let_cont], from line 383),
   Simplify counts the free occurrences of the continuation in the rebuilt
   body, leaving out uses in trap actions (lines 415 to 422). At none the
   result is the rebuilt body (lines 426 to 430 and 443 to 444); where the
   rebuilt body is one application of it with no argument and no trap
   action, the result is the rebuilt handler (lines 446 to 465); otherwise
   the [Let_cont] is made (lines 466 to 481). *)

(* A term with no exit by [k] that the handler accepts admits any
   environment for the handler, at any property. *)
Definition exits_admit_none_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (e : expr) (k : continuation)
    (params : list variable) (metadata : handler_metadata)
    (target : Typing_env.t),
    exits_shown good tenv e k metadata [] ->
    exits_admit good good' tenv e k params metadata target.

(* No use. Where the body has no exit by [k] that the handler accepts, the
   body, rebuilt with every ending permitted at its exits by [k], is a
   rebuilding of the [Let_cont], which goes wrong at such an exit. Nothing
   is asked of the handler. *)
Definition let_cont_no_use_rebuilt_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (k : continuation) (params : list variable)
    (metadata : handler_metadata) (handler body body' : expr),
    code_closed body = true ->
    exits_shown good tenv body k metadata [] ->
    rebuilt_under good tenv (answers_any_at k after) body body' ->
    rebuilt_under good tenv after
      (Let_cont_non_recursive k (Handler params metadata handler) body) body'.

(* The rebuilt body is one application of the continuation of a handler
   with no parameter: the rebuilt handler may replace the rebuilt
   [Let_cont], which run alone is its handler run alone after two steps. *)
Definition rebuilt_let_cont_jump_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (e : expr) (k : continuation)
    (metadata : handler_metadata) (handler : expr),
    hm_params_kinds metadata = [] ->
    rebuilt_under good tenv after e
      (Let_cont_non_recursive k (Handler [] metadata handler)
         (Apply_cont (Apply_cont_expr k [] None))) ->
    rebuilt_under good tenv after e handler.

(* The continuation is not free in the rebuilt body, whose code is closed:
   the rebuilt body may replace the rebuilt [Let_cont], since it leaves by
   no continuation that is not free in it ([leaves_by_free_statement]). *)
Definition rebuilt_let_cont_unused_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (e : expr) (k : continuation)
    (h : continuation_handler) (body : expr),
    code_closed body = true ->
    (* CR-someday mshinwell: [cont_free_in_expr] counts a continuation named
       by a trap action, and the count of uses of Simplify leaves those out,
       so this premise leaves out a rebuilt body in which the continuation
       is named only by a trap action. *)
    ~ cont_free_in_expr k body ->
    rebuilt_under good tenv after e (Let_cont_non_recursive k h body) ->
    rebuilt_under good tenv after e body.

(* ======================================================================== *)
(* A unit, from an environment that is not the empty one                    *)
(* ======================================================================== *)

(* [refines_from_unit_statement] at any environment under which the start
   of a unit is a start; the environment may know the symbols that the unit
   imports. The start is a premise. *)
Definition refines_from_start_unit_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop)
    (imports : list (symbol * import_class)) (tenv : Typing_env.t)
    (source target : expr) (valuation : env),
    starts good tenv (imports_statics imports) [] valuation ->
    numbers_in_range source = true ->
    expr_refines_from good tenv source target ->
    unit_refines imports source target.

(* The imports of a unit bind the symbols to valid statics
   ([statics_valid], FlambdaClosuresSpec.v): what a unit imports holds no
   value. *)
Definition imports_statics_valid_statement : Prop :=
  ∀ imports : list (symbol * import_class),
    FlambdaClosuresSpec.statics_valid (imports_statics imports).

(* So, from the environment that knows nothing, the refinement of two
   units follows from the judgement at the property that the static
   environment is valid, with [with_tags] and [with_range]: the start of a
   unit has all three. *)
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

(* The same without [with_range]. *)
Definition refines_from_valid_tags_unit_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (source target : expr),
    numbers_in_range source = true ->
    expr_refines_from
      (with_tags
         (fun (_ : Typing_env.t) (statics : static_env) (_ : env) =>
            FlambdaClosuresSpec.statics_valid statics))
      Typing_env.create source target ->
    unit_refines imports source target.

(* A refinement or a rebuilding at a property holds at every stronger
   property, since it is about fewer starts. So terms judged at a property,
   with or without the range, are all judged at the property with the
   range. *)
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

(* The way down at a stronger property. The plain implication does not
   hold, since the uses must show the stronger property too. So the
   statement assumes that at each use, a start with [good] whose variables
   and static environment are in range gives some start with [good'] from
   the same variables. [exits_shown] and [exit_in_range_statement] give
   that range. *)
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
   continuation only, so answers that say the same there may replace others
   ([rebuilt_answers_at_exits_statement]). *)
Definition apply_cont_answers_at_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after after' : answers) (ac : apply_cont) (e' : expr),
    (∀ (vars : env) (w : exit_world) (o : ending),
      exit_cont w = ac_continuation ac ->
      after' vars w o <-> after vars w o) ->
    rebuilt_under good tenv after (Apply_cont ac) e' ->
    rebuilt_under good tenv after' (Apply_cont ac) e'.

(* The two forms below are for the [Apply_cont] of Simplify. Where the
   parameters of a continuation are rewritten with some used as invariants
   and there is no extra parameter, Simplify puts the arguments of those
   first, then those of the parameters used, and drops the others
   ([make_rewrite], simplify/apply_cont_rewrite.ml, lines 155 to 240, with
   [partition_used], lines 89 to 102). For a raise whose first argument,
   the exception, is a name that no name needs, Simplify puts the constant
   zero of the machine's width for that argument and keeps the others
   ([patch_unused_exn_bucket], simplify/simplify_common.ml, lines 386 to
   413). *)

(* The world of an exit with other values. *)
Definition world_with (vs : list value) (w : exit_world) : exit_world :=
  Exit_world (exit_cont w) vs (exit_statics w) (exit_heap w) (exit_reads w).

(* What [after] says of an exit by [k] with its values mapped by [g], and
   of the other exits as they are. [answers_dropping] is this with the
   values that a mask keeps. *)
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

(* An application of [k]: a rebuilding of the application of [k] to
   arguments that have, from every start, the values of its own mapped by
   [g] is a rebuilding of it at the answers for the values mapped. The
   statement assumes that the numbers of the new arguments are in range
   where those of the application are. *)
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

(* The values that the mask [inv] keeps, then those that [used] keeps. *)
(* CR-someday mshinwell: [answers_reordered] and [answers_first_free] are tied
   by no statement of this folder to an entry of Simplify's upwards
   environment or its accumulator. *)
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

(* What [after] says of an exit by [k] with some first value, and of the
   other exits as they are. *)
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

(* The first argument replaced by a constant. An application of [k] with a
   constant for its first argument, and for the others any that have their
   values, is a rebuilding of the application, if [after] permits the
   rebuilt term to leave so at the exits by [k] whose first value is that
   constant. Where the first argument has no value the term goes wrong. *)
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

(* The rules that give the handler of a [Let_cont] its start
   ([let_cont_through_exits_shown_statement],
   [let_cont_rec_exits_shown_statement]) ask the exits of the body at
   [within] of [good] and [tenv] for every [vars]. A way down that shows
   the exits of each term at one property does not give that; one that
   shows them at the property with any list of outer places kept does. The
   definitions below give that property, the lists that it is kept for,
   and that it is kept where the rules above keep [within].

   [within_all] is [within] once for each place of the list. The first
   pair of the list is the place put last ([within_all_cons_statement]). *)
Fixpoint within_all (good : Typing_env.t -> static_env -> env -> Prop)
    (outers : list (Typing_env.t * env))
    : Typing_env.t -> static_env -> env -> Prop :=
  match outers with
  | [] => good
  | (outer, vars_outer) :: rest =>
    within (within_all good rest) outer vars_outer
  end.

(* The lists that the property is kept for under [tenv]: each environment
   of the list is well formed, and [tenv] knows every variable that it
   knows, at any name mode. *)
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

(* The lists: the list of no place; a list with one more place in front,
   with any variables, if its environment is well formed and [tenv] knows
   every variable that it knows; so with [tenv] itself in front, if it is
   well formed; and the same list under an environment that knows every
   variable that [tenv] knows. *)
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

(* The property is kept, once for each place of the list. It follows a
   [Let] whose variable the environment does not know
   ([within_follows_statement]), ... *)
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

(* The exits with every list kept: what such a way down says of a term,
   for the uses of one continuation. *)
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
