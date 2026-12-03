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


(* CR mshinwell: three claims of this file write text of the compiler as
   it has it. [let_opens_as] says what [Flambda.Let.pattern_match] does:
   the binder is opened, then [f] is applied to the pattern and the body
   (middle_end/flambda2/terms/flambda.ml, lines 1093 to 1096).
   [map_flow_acc_keeps] writes the callback that [simplify_let0] gives
   [DA.map_flow_acc]: [update_data_flow] applied to all its arguments but
   the last (simplify/simplify_let_expr.ml, lines 435 to 438).
   [simplify_named_keeps] writes the call of
   [Simplify_named.simplify_named] with the function for the bodies of
   functions that the text passes (the same file, lines 387 to 389).
   They are claims of these proofs, not a transcription of that text as
   a function (PROVENANCE.md has the row). The rest names declared
   functions and the texts of the port. This file has the MIT header of
   an original file: are more credits owed? *)

(* THE WAY DOWN OF A [Let] IN THE INDUCTION OVER A TERM: the premise
   [down_case .. is_let] of the induction (SimplifyExprInductionSpec.v)
   at the fixed parameters of SimplifyExprCorrectSpec.v
   ([correct_down_case .. is_let]): the way down at every smaller fuel
   and the way up at every fuel ([down_below]) give the way down of
   [simplify_expr] (Simplify_expr.v) at the fuel, at the terms that are
   a [Let]; the proof uses only the way down below. The theorem is
   [simplify_let_down_correct]. AND THE WAY UP OF A [Let]
   ([simplify_let_up_correct], [correct_up_case .. is_let]), at the end
   of this file: the way up at every smaller fuel ([up_below]) gives
   the way up of [rebuild_expr] at the fuel. Statements only; the proofs are in
   SimplifyLetCorrectProofs.v.

   WHAT THE TEXT DOES, AND WHAT GIVES EACH STEP. [Expr.descr] answers a
   [Let] (the reading at a [Let]); the declared [simplify_let] runs as
   its text ([let_texts], landed); [Let.pattern_match] runs as its
   first-order instance [open_let], then its function ([let_run_claims]
   below); the lifted constants are set aside; [simplify_named] answers
   (what the [Let] asks); an Invalid answer gives the terminator Invalid
   ([let_results], landed) to the [down_to_up] given, on the
   accumulator given; a result: the constants are put back, the data
   flow is recorded, the body goes down at a smaller fuel (the way down
   below, of the hypothesis), and the function that it is given
   makes the simplified [Let] ([let_results]) and calls the
   [down_to_up] given.

   THE PREMISES. The landed groups [let_texts] and [let_results], at
   the readings of every state. AND ONE NEW GROUP, [let_run_claims], 6
   fields, each ASSUMED, NOT PROVED, each at the states of record with
   [ok] (the whole of each is its field below): [Let.pattern_match]
   runs as its first-order instance and then its function, at every
   fuel; three calls that the list of record does not have keep the
   states (the opening, the declared [simplify_named] with the function
   of the text for the bodies of functions at every fuel,
   [DA.map_flow_acc] with the function of the text that records the
   binding), where to keep the states is [call_keeps]: from a state
   with [ok] that holds the inputs of the call, where the call returns
   or raises, the state after has [ok], holds the answer or the
   exception, holds what the state before held ([grows]) and comes
   after it ([stays]); two calls answer, where they return, at the
   state at which they are called ([SNR.bindings_to_place] and
   [SE.simplified_let]). IN THE COMPILER'S TERMS, one line each:
   - [let_opens_as]: [Flambda.Let.pattern_match le ~f] opens the
     binder of [le] (fresh names) and then applies [f] to the pattern
     and the body, and does nothing else;
   - [open_let_keeps]: that opening, from a state of a run that holds
     [le], ends, by an answer or an exception, at a state of a run that
     holds what it gives (the pattern and the body made, or the
     exception), keeps every entry of the tables, and comes after it;
   - [simplify_named_keeps]: [Simplify_named.simplify_named], with
     [Simplify_expr.simplify_function_body], does the same of the
     state and of its answer;
   - [map_flow_acc_keeps]: [DA.map_flow_acc] with the function of
     [Simplify_let_expr.simplify_let] that records the binding for
     the data flow does the same;
   - [bindings_to_place_same], [simplified_let_same]: the projection
     of a field of a record, and the making of a record, write
     nothing.
   WHY SO WIDE, one line each (each is asked only at the states of
   record with [ok]):
   - [let_opens_as] is asked of every function [f] and every answer
     type: the function is the rest of the text of [simplify_let], a
     closure the statement cannot name without writing out the text,
     and OCaml's [pattern_match] takes any [f] and calls it once;
   - [bindings_to_place_same] and [simplified_let_same] are asked of
     every state with [ok] and every argument: the walk meets each call
     at the state that the way down of the body ends at, which the
     statement cannot name.
   WHICH A LANDED THEOREM COULD REPLACE. None does today. An entry of
   the list of record would give each of the three that keep, at the
   states of record (as the openers of a [Let_cont] and the call of
   [DA.map_flow_acc] of the way down of an [Apply_cont] are entries
   of it): the opening of a [Let] at its first-order instance; the
   call of [DA.map_flow_acc] of Simplify_let_expr.v; the call of
   [simplify_named]. FOR THE LAST, AT A PRIMITIVE, the landed
   statements of SimplifyNamedReachSpec.v walk the arm of a
   primitive only up to its call of [try_to_reify]; to derive the
   claim there needs also the landed group [named_text] and a walk of
   the rest of the arm and of [removed_operations], whose call of
   [List.exists_] with a function of the text is not in the list.
   The two of the same state: no landed form says it of a declared
   call ([later_same] is of a nest, not a claim).

   SHUT OUT ON THE WAY DOWN, by the parameters of
   SimplifyExprCorrectSpec.v: what [named_binds_as] refuses, which is
   every answer of [simplify_named] but these two: an Invalid answer
   where the defining expression has, from no start, a value of the
   kind ([named_no_value]); and a result whose bindings to place, if
   [SNR.bindings_to_place] returns, are one kept binding of the
   pattern with the original term, whose term reads as some [d'] that
   does as the defining expression does ([named_as]). So an answer
   [Rewritten] is refused. Also shut out: a pattern that is not one
   variable. SHUT OUT ON THE WAY UP, by the arm of [asks_up_clause]
   ([let_asks_up_arm], SimplifyLetClausesSpec.v). Its whole: for the
   state [s] and the accumulator [uacc] at which the rebuilding
   starts, and for every reading by [se_parts] of the simplified
   expression as a simplified [Let] [sde] with a rest, a terminator,
   removed operations and a coldness: the variable of the [Let] is not
   in [names_of] the name occurrences of the text of [uacc]; the
   lifted constants of [sde] ([lifted_constants_from_defining_expr])
   are the empty set; [generate_phantom_lets] of the text of [uacc],
   if it returns, answers false (SO THE PHANTOM [Let]S ARE SHUT OUT
   HERE); [are_rebuilding_terms] of the text of [uacc], if it returns,
   answers what [art_rebuilds] admits; where the bindings to place of
   [sde] are exactly one kept binding of a singleton pattern of a bound
   variable [xb]: [xb] is the variable of the [Let] ([var_of]), at the
   normal mode ([bv_mode]), of the kind of the [Let] ([var_kind]), and
   the free names of the simplified defining expression are read
   ([names_read]) as the free variables of every term that it reads as
   ([result_term_reads]); and, for every simplified body that
   [se_parts] reads as that rest with the same terminator, removed
   operations and coldness, and every environment at which the [Let]
   starts ([let_starts]), the body asks [A] at the same [s] and
   [uacc].

   THE WAY UP ([simplify_let_up_correct_statement]). The statement
   fixes [R], [X], [S], [U], [W] and [I] (the same at every state);
   [Gs], [Iu], [Ps], [PRp] and [PRt] are families of the state. The
   text of [rebuild_expr] opens the simplified [Let] ([simplified_eliminator],
   landed), and its local function on the rest is [rebuild_expr] one
   unit of fuel below on the simplified body, with a function that calls
   [rebuild_let]: the way up below gives the body, rebuilt from the same
   state and accumulator under the environment that follows the [Let]
   (what the body asks is in the arm of [asks_up_clause],
   [let_asks_up_arm], SimplifyLetClausesSpec.v); the walk of
   [rebuild_let] at one binding with the flow result
   ([rebuild_let_one_binding_flow], SimplifyLetRebuildFlowSpec.v,
   proved: the walk of SimplifyLetRebuildSpec.v, and the accumulator
   handed on has the flow result of the one given, which [up_post]
   asks) gives the [Let] kept or dropped; the model's [let_rebuilt]
   and [let_rebuilt_unused] (FlambdaModelExitsSpec.v, proved) give the
   rebuilding. A simplified
   Invalid: the way up at [Invalid] (a premise, the case of [Invalid]),
   and the model's [let_wrong] and [wrong_rebuilt]. THE
   PREMISES: the groups of the walk (the landed [let_rebuild_claims],
   [inline_texts] and [inline_terms]); the landed
   [simplified_eliminator]; [correct_up_case .. is_invalid]; and ONE NEW
   GROUP, [let_up_claims], 2 fields, ASSUMED, NOT PROVED:
   - [let_parts_held]: at a state of record ([ok]), the simplified
     [Let] that [se_parts] reads of a simplified expression held at
     that state is held at that state (a field of the record; its
     statement is the Definition [let_parts_held_law], which the way up
     of a [Let_static] takes alone);
   - [no_phantom_occurrences]: at a state of record ([ok]), of an
     upwards accumulator held at that state, and of a simplified
     expression that [se_parts] reads as a simplified [Let] whose
     bindings to place are exactly one kept binding of a singleton
     pattern of a bound variable: given that the flag of phantom [Let]s
     of the text of the accumulator, if it returns, is off (a premise
     of the law), [greatest_name_mode_var] of the name occurrences of
     that text at that variable, if it returns, is absent or the normal
     mode. It is asked of that variable alone. It shuts nothing out:
     the phantom [Let]s are shut out by [let_asks_up_arm] (the flag
     answers false), above.

   This file follows no file of the compiler: it names functions of the
   Rocq text of Simplify and writes out none of them, but for what three
   claims write of the compiler's text (the CR above). *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_expr.
Require SimplifyPort.env.Upwards_acc.
From SimplifyPort.decl Require Bound_pattern Closure_info Downwards_acc
  Flambda Lifted_constant_state Name_mode Name_occurrences Named_rewrite_id
  Removed_operations Simplified_expr Simplified_named Simplify_named
  Simplify_named_result Upwards_acc Variable_.
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyReachedSpec SimplifyExprFormsSpec SimplifyExprCorrectSpec
  SimplifyLetDownSpec SimplifyLetClausesSpec SimplifyLetRebuildSpec.
From SimplifyPortAgainstModel Require SimplifyLetStaticCaseSpec
  SimplifyExprInlineUseReadingsSpec SimplifyExprExtraUseReadingsSpec.
From SimplifyPortAgainstModel Require SimplifyExprGeneralChoiceSpec.

(* SIX CLAIMS ON THE CALLS OF A [Let] THAT THE LIST OF RECORD DOES NOT
   HAVE, at a record of states. *)
Record let_run_claims (St : states) : Prop := {
  (* At a state of record ([ok]), at every fuel, for every answer type
     and every function [f]: [Let.pattern_match] runs as its
     first-order instance, then [f] on the pattern and the body that the
     instance answers. *)
  (* ASSUMED. Read: flambda.ml, Let_expr.pattern_match (the binder is
     opened, then [f] is applied). Not tested. *)
  let_opens_as :
    forall (B : Type) (le : SimplifyPort.decl.Flambda.Let.t)
      (f : SimplifyPort.decl.Bound_pattern.t ->
           SimplifyPort.decl.Flambda.Expr.t -> M B)
      (n : nat) (s : ocaml_state),
      ok St s ->
      run (SimplifyPort.decl.Flambda.Let.pattern_match le f) n s
      = run (bind (open_let le) (fun opened => f (fst opened) (snd opened)))
          n s;
  (* The first-order instance of the opening keeps the states
     ([call_keeps], from a state with [ok] that holds [le]). *)
  (* ASSUMED. An entry of the list of record would give it. Not
     tested. *)
  open_let_keeps :
    forall le : SimplifyPort.decl.Flambda.Let.t,
      call_keeps St le (open_let le);
  (* The declared [simplify_named], with the function of the text for
     the bodies of functions at every fuel, keeps the states
     ([call_keeps], from a state with [ok] that holds the accumulator,
     the pattern and the defining expression). *)
  (* ASSUMED. An entry of the list of record would give it. Not
     tested. *)
  simplify_named_keeps :
    forall (dacc : DA.t) (pattern : SimplifyPort.decl.Bound_pattern.t)
      (named : SimplifyPort.decl.Flambda.Named.t) (f : fuel),
      call_keeps St (dacc, pattern, named)
        (SimplifyPort.decl.Simplify_named.simplify_named dacc pattern named
           (SimplifyPort.Simplify_expr.simplify_function_body f));
  (* [DA.map_flow_acc], with the function of the text that records the
     binding (Simplify_let_expr.v, [update_data_flow]), keeps the
     states ([call_keeps], from a state with [ok] that holds the five
     arguments of [update_data_flow] but the last). *)
  (* ASSUMED. An entry of the list of record would give it. Not
     tested. *)
  map_flow_acc_keeps :
    forall (dacc : DA.t) (closure_info : SimplifyPort.decl.Closure_info.t)
      (lifted : SimplifyPort.decl.Lifted_constant_state.t)
      (r : SimplifyPort.decl.Simplify_named_result.t)
      (rewrite_id : SimplifyPort.decl.Named_rewrite_id.t),
      call_keeps St (dacc, closure_info, lifted, r, rewrite_id)
        (SimplifyPort.decl.Downwards_acc.map_flow_acc dacc
           (fun data_flow =>
              SimplifyPort.Simplify_let_expr.update_data_flow dacc
                closure_info lifted r rewrite_id data_flow));
  (* At a state of record ([ok]), at every fuel, where it returns:
     [SNR.bindings_to_place] answers at the state at which it is
     called. *)
  (* ASSUMED. Read: simplify/simplify_named_result.ml (a field of a
     record). Not tested. *)
  bindings_to_place_same :
    forall (r : SimplifyPort.decl.Simplify_named_result.t) (n : nat)
      (s : ocaml_state)
      (bindings : list SimplifyPort.decl.Simplified_named.binding_to_place)
      (s' : ocaml_state),
      ok St s ->
      run (SimplifyPort.decl.Simplify_named_result.bindings_to_place r) n s
      = Returned bindings s' ->
      s' = s;
  (* At a state of record ([ok]), at every fuel, where it returns:
     [SE.simplified_let] answers at the state at which it is called. *)
  (* ASSUMED. Read: simplify/simplified_expr.ml 130 to 144 (a record
     is made). Not tested. *)
  simplified_let_same :
    forall
      (bindings : list SimplifyPort.decl.Simplified_named.binding_to_place)
      (removed : SimplifyPort.decl.Removed_operations.t)
      (lifted : SimplifyPort.decl.Lifted_constant_state.t)
      (at_unit_toplevel : bool)
      (closure_info : SimplifyPort.decl.Closure_info.t)
      (rewrite_id : SimplifyPort.decl.Named_rewrite_id.t)
      (se_body : SimplifyPort.decl.Simplified_expr.t) (n : nat)
      (s : ocaml_state) (se : SimplifyPort.decl.Simplified_expr.t)
      (s' : ocaml_state),
      ok St s ->
      run
        (SimplifyPort.decl.Simplified_expr.simplified_let bindings removed
           lifted at_unit_toplevel closure_info rewrite_id se_body)
        n s
      = Returned se s' ->
      s' = s
}.

(* THE STATEMENT: at the fixed parameters, from the landed groups
   [let_texts] and [let_results] at the readings of every state and the
   six claims [let_run_claims], the premise of the way down at a [Let]
   ([correct_down_case] at [is_let]). *)
Definition simplify_let_down_correct_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state ->
          SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state ->
          SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> SimplifyPort.decl.Flambda_primitive.t ->
           FlambdaModel.named -> Prop)
    (PRt : ocaml_state -> SimplifyPort.decl.Flambda.Named.t ->
           FlambdaModel.named -> Prop)
    (good : good_type),
    (forall s : ocaml_state, let_texts (Xs s)) ->
    (forall s : ocaml_state, let_results (Xs s)) ->
    let_run_claims (record_states starts) ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let.

(* The statement above at every choice of the clauses at a direct
   call (SimplifyExprGeneralChoiceSpec.v), at the arms of a [Let] of today
   ([with_landed_let D]: this case opens them), with the same premises;
   at [D_none], the statement above. *)
Definition simplify_let_down_correct_gen_statement : Prop :=
  forall (D : SimplifyExprGeneralChoiceSpec.direct_clauses)
    (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state ->
          SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state ->
          SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> SimplifyPort.decl.Flambda_primitive.t ->
           FlambdaModel.named -> Prop)
    (PRt : ocaml_state -> SimplifyPort.decl.Flambda.Named.t ->
           FlambdaModel.named -> Prop)
    (good : good_type),
    (forall s : ocaml_state, let_texts (Xs s)) ->
    (forall s : ocaml_state, let_results (Xs s)) ->
    let_run_claims (record_states starts) ->
    SimplifyExprGeneralChoiceSpec.correct_down_case_gen
      (SimplifyExprGeneralChoiceSpec.with_landed_let D) starts Rs Xs Ss Gs Us
      Ws Is Iu Ps PRp PRt good
      is_let.

(* ======================================================================== *)
(* THE WAY UP                                                               *)
(* ======================================================================== *)

(* THE FIRST LAW OF THE WAY UP OF A [Let], on its own: at a state [s]
   of record ([ok]), where a simplified expression is held at [s] and
   [se_parts] reads it as a simplified [Let] [sde] with a rest, a
   terminator, removed operations and a coldness, [sde] is held at
   [s]. The field [let_parts_held] of [let_up_claims] is of this type; the
   way up of a [Let_static] (SimplifyLetStaticCorrectSpec.v) takes it
   alone. *)
(* ASSUMED. Read: simplify/simplified_expr.ml (the parts are fields of
   the value). MAY FAIL IF [se_parts] reads a part that the value does
   not hold. Not tested. *)
Definition let_parts_held_law (St : states) (X : expr_readings) : Prop :=
  forall (s : ocaml_state) (se : SimplifyPort.decl.Simplified_expr.t)
    (sde : SEd.simplified_defining_expr)
    (rest : SEd.simplified_lets_and_let_conts_)
    (terminator : SEd.simplified_terminator_)
    (removed : SimplifyPort.decl.Removed_operations.t) (is_cold : bool),
    SimplifyStatesSpec.ok St s -> held St s se ->
    se_parts X se = (SEd.Simplified_let sde rest, terminator, removed,
                     is_cold) ->
    held St s sde.

(* TWO LAWS OF THE STATES OF RECORD ON THE WAY UP OF A [Let]. *)
Record let_up_claims (St : states) (X : expr_readings) (U : up_readings)
    (I : inline_readings) : Prop := {
  (* The simplified [Let] that [se_parts] reads of a held simplified
     expression is held; the whole, with its guards, is
     [let_parts_held_law] above. *)
  (* ASSUMED: as [let_parts_held_law]. *)
  let_parts_held : let_parts_held_law St X;
  (* Where no phantom [Let] is made, the name occurrences of an upwards
     accumulator have the variable of a simplified [Let] of one binding
     at no mode but the normal one, or not at all. The guards: at a
     state of record ([ok]), the accumulator held at it, the simplified
     [Let] read by [se_parts], its bindings to place exactly one kept
     binding of a singleton pattern, and the flag of phantom [Let]s of
     the text of the accumulator off where it returns; the mode is that
     of [greatest_name_mode_var], where it returns. *)
  (* ASSUMED. Read: simplify/expr_builder.ml (create_let: occurrences
     are downgraded only at a phantom [Let]) and simplify/
     simplify_let_expr.ml 225 to 242 (the phantom mode is given only
     where [generate_phantom_lets] and [can_phantomise] hold; a kept
     binding asserts [Name_mode.can_be_in_terms]). MAY FAIL IF an
     occurrence in types of the variable is recorded in the name
     occurrences of the way up: terms/code_metadata.ml 446 to 450 puts
     the names of the result types of code at the mode in types. The
     terms that the choice covers have no code: no set of closures, and
     a [Let_static] only of one symbol bound to a constant that is no
     code and no closure ([let_static_class],
     SimplifyLetStaticCaseSpec.v); so the body of the [Let] adds none; the
     accumulator at which the way up of the [Let] starts holds the names
     of what is rebuilt after it, which may hold code, whose result
     types would then name the variable of the [Let] (not settled: the
     variable is not in scope there unless the code is in its body).
     Not tested. *)
  no_phantom_occurrences :
    forall (s : ocaml_state) (u : SimplifyPort.decl.Upwards_acc.t)
      (se : SimplifyPort.decl.Simplified_expr.t)
      (sde : SEd.simplified_defining_expr)
      (rest : SEd.simplified_lets_and_let_conts_)
      (terminator : SEd.simplified_terminator_)
      (removed : SimplifyPort.decl.Removed_operations.t) (is_cold : bool)
      (xb : SimplifyPort.decl.Bound_var.t)
      (sn : SimplifyPort.decl.Simplified_named.t)
      (original : option SimplifyPort.decl.Flambda.Named.t),
      SimplifyStatesSpec.ok St s -> held St s u ->
      se_parts X se = (SEd.Simplified_let sde rest, terminator, removed,
                       is_cold) ->
      SEd.bindings_to_place sde
      = [SNd.Keep_binding (BPd.Singleton xb) sn original] ->
      if_returns (UAt.generate_phantom_lets (ua_text X u))
        (fun g => g = false) ->
      if_returns
        (SimplifyPort.decl.Name_occurrences.greatest_name_mode_var
           (UAt.name_occurrences (ua_text X u)) (bv_var I xb))
        (fun m =>
           m = SimplifyPort.decl.Name_mode.Or_absent.Absent
           \/ m = SimplifyPort.decl.Name_mode.Or_absent.Present
                    SimplifyPort.decl.Name_mode.normal)
}.

(* THE STATEMENT OF THE WAY UP: at the fixed parameters, at [R], [X],
   [S], [U], [W] and [I] fixed (the other readings families of the
   state), from the claims of the walk of [rebuild_let]
   ([let_rebuild_claims]), the landed groups [inline_texts],
   [inline_terms] and [simplified_eliminator], the two laws
   [let_up_claims] and the premise of the way up at [Invalid]
   ([correct_up_case] at [is_invalid]), the premise of the way up at a
   [Let] ([correct_up_case] at [is_let]). *)
Definition simplify_let_up_correct_statement : Prop :=
  forall (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (S : switch_readings) (U : up_readings) (W : rewrite_readings)
    (I : inline_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (Iu : ocaml_state ->
          SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state ->
          SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> SimplifyPort.decl.Flambda_primitive.t ->
           FlambdaModel.named -> Prop)
    (PRt : ocaml_state -> SimplifyPort.decl.Flambda.Named.t ->
           FlambdaModel.named -> Prop)
    (good : good_type),
    let_rebuild_claims R X U I -> inline_texts X -> inline_terms R X U I ->
    simplified_eliminator X -> let_up_claims (record_states starts) X U I ->
    correct_up_case starts (fun _ => R) (fun _ => X) (fun _ => S) Gs
      (fun _ => U) (fun _ => W) (fun _ => I) Iu Ps PRp PRt good is_invalid ->
    correct_up_case starts (fun _ => R) (fun _ => X) (fun _ => S) Gs
      (fun _ => U) (fun _ => W) (fun _ => I) Iu Ps PRp PRt good is_let.

(* The statement above at every choice of the clauses at a direct
   call (SimplifyExprGeneralChoiceSpec.v), with the same premises; at
   [D_none], the statement above. *)
Definition simplify_let_up_correct_gen_statement : Prop :=
  forall (D : SimplifyExprGeneralChoiceSpec.direct_clauses)
    (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (S : switch_readings) (U : up_readings) (W : rewrite_readings)
    (I : inline_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (Iu : ocaml_state ->
          SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state ->
          SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp : ocaml_state -> SimplifyPort.decl.Flambda_primitive.t ->
           FlambdaModel.named -> Prop)
    (PRt : ocaml_state -> SimplifyPort.decl.Flambda.Named.t ->
           FlambdaModel.named -> Prop)
    (good : good_type),
    let_rebuild_claims R X U I -> inline_texts X -> inline_terms R X U I ->
    simplified_eliminator X -> let_up_claims (record_states starts) X U I ->
    SimplifyExprGeneralChoiceSpec.correct_up_case_gen D starts (fun _ => R) (fun
      _ => X) (fun _ => S) Gs
      (fun _ => U) (fun _ => W) (fun _ => I) Iu Ps PRp PRt good is_invalid ->
    SimplifyExprGeneralChoiceSpec.correct_up_case_gen D starts (fun _ => R) (fun
      _ => X) (fun _ => S) Gs
      (fun _ => U) (fun _ => W) (fun _ => I) Iu Ps PRp PRt good is_let.
