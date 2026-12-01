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

(* THE ORIGIN OF THIS FILE. The definitions and statements here are
   those of FlambdaModelExitsSpec.v, a file of the same writer, said
   of a handler that loses parameters and gains others:
   [answers_extra_at], [exits_admit_extra] and
   [let_cont_extra_rebuilt_statement] are [answers_kept_at],
   [exits_admit] and [let_cont_kept_rebuilt_statement];
   [answers_extra_among], [exits_admit_extra_outside],
   [entries_admit_extra], [handlers_rebuilt_extra] and
   [let_cont_rec_extra_rebuilt_statement] are [answers_same_among],
   [exits_admit_outside], [entries_admit], [handlers_rebuilt] and
   [let_cont_rec_rebuilt_statement], with the masks of
   FlambdaModelParamsDroppedSpec.v ([mask_fits]) and of the model
   (rewrites/params/FlambdaUnusedParamsSpec.v, [keep_all_or], a file
   of this project that has the same notice).
   [let_new_rebuilt_statement] is of the kind of the rules of a [Let]
   in FlambdaModelExitsSpec.v and has its [let_starts]. [at_places]
   is written after no definition. No file of the compiler was read
   for this file. *)

(* A [Let_cont] whose handler loses parameters and gains extra ones,
   with their arguments where its continuation is applied: the rules
   of the way up, for a [Let_cont] that is not recursive and for a
   recursive one, and the two rules of an application that go with
   them. Lemmas of the model, stated with the conditions of
   FlambdaModelExitsSpec.v, which this file requires; nothing of that
   file changes.

   This file names the model only. It is to be reviewed: the
   definitions and the statements.

   WHAT OF SIMPLIFY THE RULES ARE FOR: a continuation that Simplify
   makes again with extra parameters, each application of it having
   extra arguments (the unboxing of a parameter, for one: the handler
   gets the fields of a block as parameters, and may lose the block).
   THE ACCOUNT WAS GIVEN TO THE WRITER OF THE RULES, by the lead of
   the proofs about Simplify, by the writer of the theorems about
   Simplify's [Let_cont] and, for what is said of a number, by the
   reviewer of the statements about the model, with the files and
   the lines;
   THE WRITER OF THE RULES READ NONE OF THOSE LINES, and no Rocq text
   of Simplify. By that account, which is a reading of the text and
   no theorem: the record of the rewrite of a continuation
   (simplify/apply_cont_rewrite.ml, the type [t], lines 26 to 32,
   made by [create], lines 69 to 85) holds the usage of each
   parameter of the handler, the usage of each extra parameter, the
   extra parameters, and the extra arguments of each use;
   [make_rewrite] (lines 155 to 240) is the function that, for one
   use, takes its arguments and makes the [Let]s and the list of
   arguments; the parameters of the rebuilt handler are built
   ([get_used_params], lines 113 to 125) as the source parameters
   that are kept, in their order, then the extra parameters that are
   kept, and that twice in a recursive group: for the parameters that
   are invariant in the group, then for the others; the arguments of
   an application are put at the same places (lines 236 to 240). An
   extra argument (simplify/continuation_extra_params_and_args.ml,
   lines 18 to 22) is a [Simple] that is in scope at the application,
   or a variable that a [Let] of a primitive binds, which the rewrite
   puts before the application; for the unboxing of a parameter the
   primitive is one projection of the argument
   (simplify/unboxing/unboxing_epa.ml, lines 60 to 82), and the
   handler is simplified under an environment that defines the extra
   variables and adds a supplied type equation for the original
   parameter; in the case of a block of one tag and size its fields
   are aliases of those variables
   (simplify/unboxing/build_unboxing_denv.ml, lines 20 to 59; who
   gave the account did not read line by line the cases of a closure
   and of a variant, which that file has too). OF A NUMBER THE
   ACCOUNT SAYS NO MORE THAN THAT: the reviewer of the statements
   about the model read in that file, and told the writer of the
   rules, that lines 28 to 32 define the extra variable and add the
   supplied shape, that the shapes of the numbers are built at lines
   198 to 290, and that the shapes supplied for [Naked_int8] and for
   [Naked_int16] (lines 223 to 233) do not mention the new variable.
   The extra arguments may differ from one application to another.

   THE FOUR THINGS THAT A RULE IS GIVEN, for a continuation, and where
   the account says that they come from. THE MASK: which parameters
   of the handler of the term stay (the usage of each parameter, in
   the record of the rewrite). THE EXTRA PARAMETERS: variables (the
   extra parameters of that record that their usage keeps). THE
   PLACES:
   for each parameter of the rebuilt handler, in its order, whether
   it is the next of the parameters that stay or the next of the
   extra ones ([at_places]; the order in which the text builds the
   list, above). WHAT MAY BE PASSED ([passes]): for an exit of the
   term by the continuation, the values that may be passed for the
   extra parameters; the rules are for any such relation, and their
   user chooses one that every application satisfies and that
   suffices for the environment of the handler (for an unboxing: the
   value is the projection of the value of the argument).

   WHAT THE RULES SAY. The body is rebuilt with each exit by the
   continuation become an exit by it with the values that the mask
   keeps and, at the places of the extra parameters, SOME values that
   may be passed for that exit ([answers_extra_at]; in a recursive
   group, [answers_extra_among], and so are the handlers rebuilt).
   Every entry into the handler starts a run under the environment of
   the handler with ALL the parameters of the handler of the term and
   the extra parameters bound, whatever values are passed that may be
   ([exits_admit_extra], [entries_admit_extra]): so the environment
   may say something of a parameter that goes, and of an extra one.
   The rebuilt handler is a rebuilding of the handler under that
   environment. It does not use a parameter that goes ([mask_fits]),
   and the handler of the term does not use an extra parameter: so
   each runs from the variables that the machine gives it as from
   those that the judgement gives the two. Then the rebuilt
   [Let_cont] is a rebuilding of the [Let_cont].

   THE TWO RULES OF AN APPLICATION. [apply_cont_extra_at_statement]
   (and [apply_cont_extra_among_statement]): an application of the
   continuation with the arguments that the mask keeps and, at the
   places of the extra parameters, [Simple]s that have, from every
   start, values that may be passed. [let_new_rebuilt_statement]: a
   [Let] of a new variable put before a rebuilt term, for an extra
   argument that the rewrite binds first. It is another rule than
   FlambdaModelLetAddedSpec.let_added_rebuilt_statement: there the
   [Let] binds again, to a [Simple] that has its value, a variable
   that the start binds, and the environment stays; here the variable
   is not free in the term, the defining expression is any that has a
   value from every start and changes nothing, and what is under the
   [Let] is rebuilt under an environment that follows it.

   WHAT THE USER OWES. The relation [passes], and that every
   application satisfies it; that the defining expression of a [Let]
   put before an application has a value from every start
   ([named_gives_value]: for a projection, that the argument is a
   block that has the field); the entries with the extra parameters
   bound; that the extra parameters are not parameters of the handler
   of the term and are not free in it; that the rebuilt handler
   accepts the values that it is passed wherever the handler of the
   term accepts its own ([accepts]).

   THE WAY DOWN IS NOT HERE. The rules of the way down of a
   [Let_cont] in FlambdaModelExitsSpec.v
   ([let_cont_exits_shown_statement],
   [let_cont_rec_exits_shown_statement]) stand under their own
   premises: they ask that every entry start a run under the
   environment of the handler with the parameters of the handler of
   the term bound and no other ([exits_admit], [entries_admit]).
   [exits_admit_extra] and [entries_admit_extra] do not give that at
   the same environment: an environment that defines an extra
   parameter is satisfied with that parameter bound to a value that
   may be passed, and need not be without it. So who uses those rules
   with a handler that has extra parameters owes their premise apart,
   or uses the rules of the way down with the extra parameters, which
   are in FlambdaModelLetContExtraDownSpec.v.

   WITH A [Let] AROUND THE REBUILT HANDLER
   (FlambdaModelLetAddedSpec.v): THE RULES OF THIS FILE DO NOT SUFFICE.
   By the account in the head of that file the variable of such a
   [Let] is a parameter that the analysis of aliases removed, an
   original one or an extra one; and by a count of the tester, which
   the head of FlambdaModelLetContExtraMaskedSpec.v tells (the writer
   of the rules did not read it), its [Simple] is most often a new
   extra parameter that is a variable which the term has already.
   The rules here give the rebuilt handler EVERY extra parameter that
   they are given, and ask that none is free in the handler of the
   term. The rules of FlambdaModelLetContExtraMaskedSpec.v, which
   are these with three changes, are for that.

   NOT COVERED. An extra parameter that is a variable which the term
   has already (by the account, the aliases that the flow analysis
   finds: such a variable need not be new for the handler). A call
   that returns to the continuation (by the account, a third kind of
   extra argument, over the values that the call returns). An
   application whose extra arguments the rewrite says are invalid
   (the application is not made). Parameters put in another order
   than that of the handler of the term. A handler of a recursive
   group that has no environment: what FlambdaModelExitsSpec.v says
   of the rule of a recursive [Let_cont] stands. The rules are about
   the model only: that a term which Simplify makes reads as the
   rebuilt term of a rule, with those four things, is not proved
   here.

   The proofs are in FlambdaModelLetContExtraProofs.v, which needs no
   review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaBindersSpec FlambdaRunUnderSpec
  FlambdaNominalSpec FlambdaUnusedParamsSpec FlambdaWellFormedSpec
  FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The places of the parameters that stay and of the extra ones             *)
(* ======================================================================== *)

(* The list that has, at each place, the next element of [kept] where
   the place says so, and else the next element of [extras]. It ends
   where a list has no next element. *)
Fixpoint at_places {A : Type} (places : list bool) (kept extras : list A)
    : list A :=
  match places with
  | [] => []
  | true :: places =>
    match kept with
    | a :: kept => a :: at_places places kept extras
    | [] => []
    end
  | false :: places =>
    match extras with
    | a :: extras => a :: at_places places kept extras
    | [] => []
    end
  end.

(* The places are those of so many elements that stay and so many
   extra ones. *)
Definition places_fit (places : list bool) (kept extra : nat) : Prop :=
  length (filter (fun place : bool => place) places) = kept
  ∧ length (filter negb places) = extra.

(* The world of an exit with the values that the mask keeps and the
   extra values, at their places. *)
Definition world_at_places (mask : option (list bool)) (places : list bool)
    (extras : list value) (w : exit_world) : exit_world :=
  world_with (at_places places (keep_all_or mask (exit_values w)) extras) w.

(* ======================================================================== *)
(* A [Let] of a new variable before a rebuilt term                          *)
(* ======================================================================== *)

(* From every start under [tenv], with closed static code and in
   range, the defining expression has a value of the kind, in range,
   and leaves the heap and the record as they are. *)
Definition named_gives_value
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (kind : flambda_kind) (d : named) : Prop :=
  ∀ (statics : static_env) (hp : heap) (rd : read_record)
    (vars valuation : env),
    starts good tenv statics vars valuation ->
    static_code_closed statics ->
    env_in_range vars ->
    statics_in_range statics ->
    heap_in_range hp ->
    ∃ v : value,
      exec_named statics hp rd vars d = Some (v, hp, rd)
      ∧ kind_of_value v = kind
      ∧ value_in_range v = true.

(* The way up, a [Let] of a new variable added. The variable is not
   free in the term; the defining expression has a value from every
   start; [e'] is a rebuilding of [e] under an environment that
   follows the [Let] ([let_starts] of FlambdaModelExitsSpec.v), and
   the answers say the same with the variable bound: the [Let] around
   [e'] is a rebuilding of [e]. *)
Definition let_new_rebuilt_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv tenv' : Typing_env.t) (after : answers) (x : variable)
    (kind : flambda_kind) (d : named) (e e' : expr),
    ~ var_free_in_expr x e ->
    named_gives_value good tenv kind d ->
    let_starts good good' tenv x kind d tenv' ->
    answers_stable [x] after ->
    rebuilt_under good' tenv' after e e' ->
    rebuilt_under good tenv after e (Let x kind d e').

(* ======================================================================== *)
(* A [Let_cont] that is not recursive                                       *)
(* ======================================================================== *)

(* [after], but for the exits by [k]: where the handler with this
   metadata accepts the values of the exit, the rebuilt term leaves
   by [k] with the values that the mask keeps and, at the places of
   the extra parameters, some values that may be passed for that
   exit; where it does not, every ending is permitted (as in
   [answers_kept_at] of FlambdaModelExitsSpec.v). *)
Definition answers_extra_at (k : continuation) (metadata : handler_metadata)
    (mask : option (list bool)) (places : list bool)
    (passes : exit_world -> list value -> Prop) (after : answers) : answers :=
  fun (vars : env) (w : exit_world) (o : ending) =>
    if Pos.eqb (exit_cont w) k
    then
      accepts metadata w ->
      ∃ extras : list value,
        passes w extras ∧ o = Leaves (world_at_places mask places extras w)
    else after vars w o.

(* Stated, so that no proof need unfold it. *)
Definition extra_at_parts_statement : Prop :=
  ∀ (k : continuation) (metadata : handler_metadata)
    (mask : option (list bool)) (places : list bool)
    (passes : exit_world -> list value -> Prop) (after : answers)
    (vars : env) (w : exit_world) (o : ending),
    (exit_cont w = k ->
     answers_extra_at k metadata mask places passes after vars w o
     <-> (accepts metadata w ->
          ∃ extras : list value,
            passes w extras
            ∧ o = Leaves (world_at_places mask places extras w)))
    ∧ (exit_cont w <> k ->
       answers_extra_at k metadata mask places passes after vars w o
       <-> after vars w o).

(* It keeps the three properties of answers. *)
Definition extra_at_avoid_statement : Prop :=
  ∀ (k k0 : continuation) (metadata : handler_metadata)
    (mask : option (list bool)) (places : list bool)
    (passes : exit_world -> list value -> Prop) (after : answers),
    answers_avoid k after ->
    answers_avoid k (answers_extra_at k0 metadata mask places passes after).

Definition extra_at_stable_statement : Prop :=
  ∀ (params : list variable) (k : continuation) (metadata : handler_metadata)
    (mask : option (list bool)) (places : list bool)
    (passes : exit_world -> list value -> Prop) (after : answers),
    answers_stable params after ->
    answers_stable params
      (answers_extra_at k metadata mask places passes after).

Definition extra_at_fail_any_statement : Prop :=
  ∀ (k : continuation) (metadata : handler_metadata)
    (mask : option (list bool)) (places : list bool)
    (passes : exit_world -> list value -> Prop) (after : answers),
    answers_fail_any after ->
    answers_fail_any (answers_extra_at k metadata mask places passes after).

(* THE LEAF. An application of [k]: the application with the
   arguments that the mask keeps and, at the places of the extra
   parameters, the [Simple]s [extra_args] is a rebuilding of it, if
   those [Simple]s have, from every start where the arguments of the
   application have values that the handler accepts, values that may
   be passed for that exit. *)
Definition apply_cont_extra_at_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (metadata : handler_metadata)
    (mask : option (list bool)) (places : list bool)
    (passes : exit_world -> list value -> Prop) (ac : apply_cont)
    (extra_args : list simple),
    (∀ (statics : static_env) (hp : heap) (rd : read_record)
       (vars valuation : env) (vs : list value),
      starts good tenv statics vars valuation ->
      static_code_closed statics ->
      start_in_range (Apply_cont ac) vars statics hp ->
      eval_simples vars (ac_args ac) = Some vs ->
      accepts metadata (Exit_world (ac_continuation ac) vs statics hp rd) ->
      ∃ extras : list value,
        eval_simples vars extra_args = Some extras
        ∧ passes (Exit_world (ac_continuation ac) vs statics hp rd) extras) ->
    rebuilt_under good tenv
      (answers_extra_at (ac_continuation ac) metadata mask places passes
         after)
      (Apply_cont ac)
      (Apply_cont
         (Apply_cont_expr (ac_continuation ac)
            (at_places places (keep_all_or mask (ac_args ac)) extra_args)
            (ac_trap_action ac))).

(* Every exit of the term by [k] admits [target] for a handler with
   these parameters and the extra parameters [extra], defined where
   the run started: at an exit whose values are of the kinds that the
   handler gives and of what it states of them, some values may be
   passed for the extra parameters; and whatever values may be, they
   are in range and, with the parameters bound to the values of the
   exit and the extra parameters to those, a run starts under
   [target], with the static environment of the exit and a valuation
   that is [good']. With no extra parameter and the one list of no
   value passed it is [exits_admit] of FlambdaModelExitsSpec.v. *)
Definition exits_admit_extra
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (e : expr) (k : continuation)
    (params : list variable) (metadata : handler_metadata)
    (extra : list variable) (passes : exit_world -> list value -> Prop)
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
    (∃ extras : list value, passes w extras)
    ∧ ∀ extras : list value,
        passes w extras ->
        forallb value_in_range extras = true
        ∧ ∃ all_vars valuation' : env,
            bind_params extra extras handler_vars = Some all_vars
            ∧ starts good' target (exit_statics w) all_vars valuation'.

(* THE WAY UP. As [let_cont_kept_rebuilt_statement] of
   FlambdaModelExitsSpec.v, but the rebuilt handler has, at their
   places, the parameters that the mask keeps and the extra
   parameters. The extra parameters are not parameters of the handler
   of the term and are not free in it; the rebuilt handler accepts
   the values that it is passed wherever the handler of the term
   accepts its own; the body is rebuilt under [answers_extra_at]; and
   the handler is rebuilt under an environment that every exit of the
   body by [k] admits, with all its parameters and the extra ones
   ([exits_admit_extra]). NO STATEMENT HERE IS OF THE WAY DOWN: see
   the head. *)
Definition let_cont_extra_rebuilt_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv target : Typing_env.t) (after : answers) (k : continuation)
    (params : list variable) (metadata metadata' : handler_metadata)
    (mask : option (list bool)) (places : list bool) (extra : list variable)
    (passes : exit_world -> list value -> Prop)
    (handler handler' body body' : expr),
    code_closed body = true ->
    code_closed body' = true ->
    answers_avoid k after ->
    answers_stable (params ++ extra) after ->
    mask_fits mask params handler' ->
    places_fit places (length (keep_all_or mask params)) (length extra) ->
    (∀ z : variable, z ∈ extra -> z ∉ params ∧ ~ var_free_in_expr z handler)
    ->
    (∀ (w : exit_world) (extras : list value),
      accepts metadata w ->
      passes w extras ->
      accepts metadata' (world_at_places mask places extras w)) ->
    exits_admit_extra good good' tenv body k params metadata extra passes
      target ->
    rebuilt_under good tenv
      (answers_extra_at k metadata mask places passes after) body body' ->
    rebuilt_under good' target after handler handler' ->
    rebuilt_under good tenv after
      (Let_cont_non_recursive k (Handler params metadata handler) body)
      (Let_cont_non_recursive k
         (Handler (at_places places (keep_all_or mask params) extra) metadata'
            handler')
         body').

(* ======================================================================== *)
(* A recursive [Let_cont]                                                   *)
(* ======================================================================== *)

(* [after], but for the exits by the continuations [ks], where the
   rebuilt term leaves by the same continuation with the values that
   the mask of that continuation keeps and, at the places of its
   extra parameters, some values that may be passed for that exit.
   (As in [answers_same_among] of FlambdaModelExitsSpec.v, nothing is
   set apart where a handler does not accept the values.) *)
Definition answers_extra_among (mask_at : continuation -> option (list bool))
    (places_at : continuation -> list bool)
    (passes_at : continuation -> exit_world -> list value -> Prop)
    (ks : list continuation) (after : answers) : answers :=
  fun (vars : env) (w : exit_world) (o : ending) =>
    if among (exit_cont w) ks
    then
      ∃ extras : list value,
        passes_at (exit_cont w) w extras
        ∧ o
          = Leaves
              (world_at_places (mask_at (exit_cont w))
                 (places_at (exit_cont w)) extras w)
    else after vars w o.

(* Stated, so that no proof need unfold it. *)
Definition extra_among_parts_statement : Prop :=
  ∀ (mask_at : continuation -> option (list bool))
    (places_at : continuation -> list bool)
    (passes_at : continuation -> exit_world -> list value -> Prop)
    (ks : list continuation) (after : answers) (vars : env)
    (w : exit_world) (o : ending),
    (among (exit_cont w) ks = true ->
     answers_extra_among mask_at places_at passes_at ks after vars w o
     <-> ∃ extras : list value,
           passes_at (exit_cont w) w extras
           ∧ o
             = Leaves
                 (world_at_places (mask_at (exit_cont w))
                    (places_at (exit_cont w)) extras w))
    ∧ (among (exit_cont w) ks = false ->
       answers_extra_among mask_at places_at passes_at ks after vars w o
       <-> after vars w o).

(* It keeps the three properties of answers. *)
Definition extra_among_avoid_statement : Prop :=
  ∀ (k : continuation) (mask_at : continuation -> option (list bool))
    (places_at : continuation -> list bool)
    (passes_at : continuation -> exit_world -> list value -> Prop)
    (ks : list continuation) (after : answers),
    answers_avoid k after ->
    answers_avoid k
      (answers_extra_among mask_at places_at passes_at ks after).

Definition extra_among_stable_statement : Prop :=
  ∀ (params : list variable) (mask_at : continuation -> option (list bool))
    (places_at : continuation -> list bool)
    (passes_at : continuation -> exit_world -> list value -> Prop)
    (ks : list continuation) (after : answers),
    answers_stable params after ->
    answers_stable params
      (answers_extra_among mask_at places_at passes_at ks after).

Definition extra_among_fail_any_statement : Prop :=
  ∀ (mask_at : continuation -> option (list bool))
    (places_at : continuation -> list bool)
    (passes_at : continuation -> exit_world -> list value -> Prop)
    (ks : list continuation) (after : answers),
    answers_fail_any after ->
    answers_fail_any
      (answers_extra_among mask_at places_at passes_at ks after).

(* THE LEAF, in a group: as [apply_cont_extra_at_statement], of an
   application of a continuation of the group. *)
Definition apply_cont_extra_among_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (mask_at : continuation -> option (list bool))
    (places_at : continuation -> list bool)
    (passes_at : continuation -> exit_world -> list value -> Prop)
    (ks : list continuation) (after : answers) (ac : apply_cont)
    (extra_args : list simple),
    among (ac_continuation ac) ks = true ->
    (∀ (statics : static_env) (hp : heap) (rd : read_record)
       (vars valuation : env) (vs : list value),
      starts good tenv statics vars valuation ->
      static_code_closed statics ->
      start_in_range (Apply_cont ac) vars statics hp ->
      eval_simples vars (ac_args ac) = Some vs ->
      ∃ extras : list value,
        eval_simples vars extra_args = Some extras
        ∧ passes_at (ac_continuation ac)
            (Exit_world (ac_continuation ac) vs statics hp rd) extras) ->
    rebuilt_under good tenv
      (answers_extra_among mask_at places_at passes_at ks after)
      (Apply_cont ac)
      (Apply_cont
         (Apply_cont_expr (ac_continuation ac)
            (at_places (places_at (ac_continuation ac))
               (keep_all_or (mask_at (ac_continuation ac)) (ac_args ac))
               extra_args)
            (ac_trap_action ac))).

(* [exits_admit_outside] of FlambdaModelExitsSpec.v, with the extra
   parameters: every exit of the term by [k] admits [target] for a
   handler with these parameters and the extra parameters [extra]
   that is DEFINED OUTSIDE THE TERM, under variables [def_vars], over
   which the term runs with the variables [bound] bound. Some values
   may be passed for the extra parameters; whatever values may be,
   they are in range and, with the parameters and the extra
   parameters bound over [def_vars], a run starts under [target].
   WHERE [target] IS NO ENVIRONMENT, THE TERM HAS NO SUCH EXIT. *)
Definition exits_admit_extra_outside
    (good : env -> Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (bound : list variable) (e : expr)
    (k : continuation) (params : list variable) (metadata : handler_metadata)
    (extra : list variable) (passes : exit_world -> list value -> Prop)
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
      (∃ extras : list value, passes w extras)
      ∧ ∀ extras : list value,
          passes w extras ->
          forallb value_in_range extras = true
          ∧ ∃ all_vars valuation' : env,
              bind_params extra extras handler_vars = Some all_vars
              ∧ starts (good def_vars) target_env (exit_statics w) all_vars
                  valuation'
    | None => False
    end.

(* THE ENTRIES OF THE HANDLERS, with the extra parameters:
   [entries_admit] of FlambdaModelExitsSpec.v, where a handler that
   has an environment is judged with its parameters and its extra
   parameters bound. An entry from the body starts under the
   environment of the [Let_cont]; an entry from a handler of the
   group that has an environment starts under it with the parameters
   and the extra parameters of that handler bound. *)
Definition entries_admit_extra
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (target : continuation -> option Typing_env.t)
    (extra_at : continuation -> list variable)
    (passes_at : continuation -> exit_world -> list value -> Prop)
    (handlers : list (continuation * continuation_handler)) (body : expr)
    : Prop :=
  ∀ (k : continuation) (params : list variable) (metadata : handler_metadata)
    (handler : expr),
    lookup k handlers = Some (Handler params metadata handler) ->
    exits_admit_extra_outside (within good tenv) tenv [] body k params
      metadata (extra_at k) (passes_at k) (target k)
    ∧ ∀ (k_from : continuation) (params_from : list variable)
        (metadata_from : handler_metadata) (handler_from : expr)
        (target_from : Typing_env.t),
        lookup k_from handlers
        = Some (Handler params_from metadata_from handler_from) ->
        target k_from = Some target_from ->
        exits_admit_extra_outside (within good tenv) target_from
          (params_from ++ extra_at k_from) handler_from k params metadata
          (extra_at k) (passes_at k) (target k).

(* THE HANDLERS REBUILT. Each handler of the group that has an
   environment has, in the rebuilt group, a handler of the same
   continuation with, at their places, the parameters that the mask
   of the continuation keeps and its extra parameters; the mask fits
   that handler; the extra parameters are not parameters of the
   handler of the group and are not free in it; that handler accepts
   the values that it is passed wherever the handler of the group
   accepts its own; and it is a rebuilding of the handler of the
   group under its environment, where all the parameters and the
   extra ones are bound. Of a handler that has no environment THIS
   asks nothing. *)
Definition handlers_rebuilt_extra
    (good : Typing_env.t -> static_env -> env -> Prop)
    (target : continuation -> option Typing_env.t)
    (mask_at : continuation -> option (list bool))
    (places_at : continuation -> list bool)
    (extra_at : continuation -> list variable)
    (passes_at : continuation -> exit_world -> list value -> Prop)
    (after : answers)
    (handlers handlers' : list (continuation * continuation_handler)) : Prop :=
  ∀ (k : continuation) (params : list variable) (metadata : handler_metadata)
    (handler : expr) (target_env : Typing_env.t),
    lookup k handlers = Some (Handler params metadata handler) ->
    target k = Some target_env ->
    ∃ (metadata' : handler_metadata) (handler' : expr),
      lookup k handlers'
      = Some
          (Handler
             (at_places (places_at k) (keep_all_or (mask_at k) params)
                (extra_at k))
             metadata' handler')
      ∧ mask_fits (mask_at k) params handler'
      ∧ places_fit (places_at k) (length (keep_all_or (mask_at k) params))
          (length (extra_at k))
      ∧ (∀ z : variable,
          z ∈ extra_at k -> z ∉ params ∧ ~ var_free_in_expr z handler)
      ∧ (∀ (w : exit_world) (extras : list value),
          accepts metadata w ->
          passes_at k w extras ->
          accepts metadata'
            (world_at_places (mask_at k) (places_at k) extras w))
      ∧ rebuilt_under good target_env after handler handler'.

(* THE WAY UP. As [let_cont_rec_rebuilt_statement] of
   FlambdaModelExitsSpec.v, UNDER ALL ITS PREMISES, but each handler
   that has an environment has in the rebuilt group, at their places,
   the parameters that the mask of its continuation keeps and its
   extra parameters ([handlers_rebuilt_extra]); the body and those
   handlers are rebuilt under [answers_extra_among]; every entry into
   a handler starts a run under the environment of that handler with
   all its parameters and its extra parameters bound
   ([entries_admit_extra]); and the answers say the same with those
   bound. NO STATEMENT HERE IS OF THE WAY DOWN: see the head. *)
Definition let_cont_rec_extra_rebuilt_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (target : continuation -> option Typing_env.t)
    (mask_at : continuation -> option (list bool))
    (places_at : continuation -> list bool)
    (extra_at : continuation -> list variable)
    (passes_at : continuation -> exit_world -> list value -> Prop)
    (after : answers)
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
      answers_stable (params ++ extra_at k) after) ->
    entries_admit_extra good tenv target extra_at passes_at handlers body ->
    rebuilt_under good tenv
      (answers_extra_among mask_at places_at passes_at (map fst handlers)
         after)
      body body' ->
    handlers_rebuilt_extra good target mask_at places_at extra_at passes_at
      (answers_extra_among mask_at places_at passes_at (map fst handlers)
         after)
      handlers handlers' ->
    rebuilt_under good tenv after (Let_cont_recursive handlers body)
      (Let_cont_recursive handlers' body').
