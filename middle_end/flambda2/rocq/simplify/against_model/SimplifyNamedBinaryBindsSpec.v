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


(* [simplify_named] AT A BINARY PRIMITIVE GIVES THE [Let] WHAT ITS RULES
   TAKE: one statement of [simplify_named] of Simplify
   (Simplify_named.v), where the defining expression is a binary
   primitive and the pattern binds one variable at the normal name
   mode. It is the function that calls [simplify_primitive]
   (SimplifyPrimitiveBinaryBindsSpec.v) and makes of its result what
   the function of the [Let] takes: a result that is Invalid, or the
   one binding to place and the accumulator after it.

   THE CONCLUSION ([named_binds]), WHERE THE PRIMITIVE READS
   ([binary_primitive_reads] answers a primitive of the model): the
   answer is not [Rewritten], and
   - it is Invalid, and the primitive has no value ([never_runs]);
   - or it is a result [Ok] of which TWO DECLARED GETTERS are read.
     IF [bindings_to_place] RETURNS, it returns ONE binding, which
     keeps the pattern given, with a term that reads as SOME term of
     the model that the primitive runs as ([runs_as]) and with the
     defining expression given as its original. IF [dacc] RETURNS, it
     returns an accumulator that reads as SOME environment that
     follows the [Let] ([let_starts]: from a start under the
     environment given ([starts good]), where the primitive has run
     in range to a value of the kind, a run starts under it with the
     variable bound to the value). EACH OF THE TWO IS OF EVERY FUEL
     AND EVERY STATE: they are two separate statements, neither getter
     is said to return, and the two are not one trace. It is not said
     that [simplify_named] calls them.
   OF A PRIMITIVE THAT DOES NOT READ THE CONCLUSION IS TRUE, AND SAYS
   NOTHING: not that the answer is not [Rewritten], and not that the
   branch that reifies is not reached.
   The model's term is the primitive ON THE ARGUMENTS THAT THE TERM
   HAS. Of an Invalid answer nothing is read. WHICH OPERATIONS THE
   ANSWER COUNTS AS REMOVED IS NOT SAID.

   WHAT THE TEXT DOES there (Simplify_named.v, the lines 69 to 250 and
   317 to 333 of the original), and what the proof has of each step.
   1. The pattern is at the normal mode, and is one variable (a
      premise, [pattern_binds], on the declared calls).
   2. The cost of specialization is noted in the accumulator
      ([DA.map_denv] with [DE.map_specialization_cost]): it changes
      the accumulator and not its typing environment (two claims of
      text, and a proof).
   3. The debugging information is completed (a declared call; nothing
      is needed of it).
   4. [simplify_primitive] is called (a declared call: it runs as its
      text, and the theorem of SimplifyPrimitiveBinaryBindsSpec.v
      says what its result is).
   5. A result that is Invalid gives the answer Invalid. For a result
      with a term: where the checks of invariants are on and the
      variable is not in the environment of the result, THE COMPILER
      STOPS WITH A FATAL ERROR. The statement is of a call that
      returns ([if_returns]): it holds of that run, and says nothing
      of it. The flag [try_reify] of the result is false
      ([does_not_reify]), so the binding is kept as the result has it
      ([Simplify_named_result.create]). UNDER THE PREMISES, AND WHERE
      THE PRIMITIVE READS ([binary_primitive_reads] answers a
      primitive of the model), THE BRANCH THAT REIFIES IS NOT REACHED.
   6. [simplify_named] counts the operations removed (a function of
      the text, of which nothing is needed) and returns.

   Under the readings, the twenty groups of claims of
   SimplifyPrimitiveBinaryBindsSpec.v, the four premises of the
   theorem about [arg_kind_mismatch] that its statement takes (three
   contracts of the kit and the group [writes_no_reference],
   SimplifyArgKindMismatchSpec.v), the group [library]
   (SimplifyExprContractsSpec.v: a fatal error that is raised again is
   raised) and two new groups, below. AND UNDER ALL THE PREMISES OF THE
   STATEMENT.

   TWO NEW GROUPS OF CLAIMS, 4 CLAIMS. EACH IS ASSUMED, NOT PROVED.
   Each has a comment that begins ASSUMED.
   - [named_texts], 2 fields: [simplify_primitive] and
     [DE.map_specialization_cost] run as their texts. THE FIRST IS THE
     WHOLE OF Simplify_primitive.v, for a primitive of every arity.
   - [named_results], 2 fields: what the two getters return of what
     [Simplify_named_result.create] returns: the list of the one
     binding given, and the accumulator given.
   WHAT WAS TESTED, on 27 November 2026, outside this tree: each of
   the four claims; none fails. The line of evidence of each says on
   which inputs. LIMITS of that evidence: one OCaml state, the inputs
   tried, the extraction trusted. A test is no proof.

   THE PREMISES.
   - The accumulator reads as [tenv]; the two arguments read, and the
     model's environment has each at the normal mode; the types of the
     environment are well formed; the variable reads as [x_m] at the
     normal mode: as in SimplifyPrimitiveBinaryBindsSpec.v.
   - [pattern_binds]: the name mode of the pattern is the normal one,
     and the pattern is the one variable [x]. NESTS ON THE DECLARED
     CALLS [Bound_pattern.name_mode], [Name_mode.is_normal] and
     [Bound_pattern.must_be_singleton].
   - [primitive_premises]: the two premises of
     SimplifyPrimitiveBinaryBindsSpec.v that are nests
     ([cse_finds_nothing], [premises_after_cse]), ASKED OF WHAT THE
     CALLS RETURN: of the accumulator that [DA.map_denv] returns and of
     the debugging information that [DE.add_inlined_debuginfo]
     returns. Each call is asked at every fuel and in every state: IT
     IS NOT ONE TRACE OF ONE RUN.

   REACH: SAYS NOTHING OF THE COMPILER AS STATED: it assumes
   [make_constant_of_number] and [make_zero] of [makers];
   [make_naked_constant] of [result_makers]; [make_bool_constant] of
   [physical_equality]; [num_minus_one] of [numbers], which cannot all
   hold of the compiler, with no condition on the reading (README.md,
   the section CLAIMS THAT DO NOT HOLD OF THE COMPILER).

   ON RUNS: reach not shown (the parts of the premises that a run can
   decide hold together on states built by hand, in calls of
   [simplify_named] and not in a run of Simplify on a term:
   t56_witness_named.txt, outside this tree).

   WITNESSES THAT PREMISES CAN HOLD, OF THE MODEL'S SIDE. A WITNESS OF
   THE SIDE ON CALLS, AND ONE OF ALL THE PREMISES TOGETHER, IS NOT YET
   ESTABLISHED.
   - The premises that are about the model: PROVED TOGETHER of two
     closed instances, in SimplifyBindsWitnessSpec.v.
   - The premises on what calls return ([pattern_binds], the nests of
     [primitive_premises]): PARTS OF THEM SEEN ON TEST CALLS, which are
     calls of the function on states built by hand, and not runs of
     Simplify on a term.
     Tested, outside this tree, on 27 November 2026: 7512 calls of
     [simplify_named] on a pattern of one variable and a binary
     primitive that reads (the accumulators, primitives and simples
     of the test of [simplify_primitive]). On all: the two calls that
     [pattern_binds] is of answered as it asks, the two arguments
     were known at the normal mode, and the types of the environment
     were well formed. On 7491: the parts of [primitive_premises] that
     a call can decide held. ON THOSE 7491 TEST CALLS ALL THE PARTS
     OBSERVED HELD AT ONCE, and [simplify_named] returned. THAT IS NOT
     THE PREMISES THEMSELVES, which are of every fuel and every state.
     The 21 others: 20 where a comparison is recovered, and 1 where
     the check that [apply_cse] answers none failed (the test seeds
     there a primitive that the common subexpressions have; its
     output does not tell a hit from an exception). What is decided
     in part only, and what is not for a test call, is said in
     SimplifyPrimitiveBinaryBindsSpec.v.
     TEST CALLS, HOWEVER MANY, DO NOT PROVE A PREMISE THAT IS OF EVERY
     FUEL AND EVERY STATE: they show that the parts of it that a call
     can decide held on the calls tried.

   THE FIRST OPEN POINT, FOR THE STATEMENT OF THE [Let] THAT WILL USE
   THIS ONE. [x] is the variable of the pattern that [simplify_named]
   is given. Where the function of the [Let] opens the term
   ([Let.pattern_match]), THE OPENING SHOWS A FRESH VARIABLE, AND NOT
   THE ONE THAT THE TERM STORES (seen by a test on every opening
   tried). This statement asks only that [x] reads as [x_m] and that
   the environment has not [x_m]: it is about the variable that the
   opening shows. The statement of the [Let] has to say which variable
   its reading of the term has, and what joins the term stored to the
   term opened (a renaming of the bound variable).

   NOT COVERED: a defining expression that is no primitive (a simple,
   a set of closures, static constants, a [Rec_info]); a primitive
   that is not binary; a pattern at another name mode than the normal
   one (the text then puts the canonical elements for the arguments
   and calls no simplification); a pattern that is not one variable;
   a result with the flag [try_reify] true, and so reification and
   the constants that it lifts (no binary primitive that is covered
   gives the flag true); a [Rewritten] result; and what
   SimplifyPrimitiveBinaryBindsSpec.v does not cover (a primitive that
   the common subexpressions have; a primitive that the dispatcher's
   table does not cover).
   NOT SAID: that [simplify_named] returns; which operations it counts
   as removed; what the caller does with the answer. The limits of
   every theorem over the contracts are in the head of
   SimplifyContractsSpec.v.

   The proof is in SimplifyNamedBinaryBindsProofs.v. This file follows
   no file of the compiler: it names the functions of the Rocq text of
   Simplify, and writes out none of them. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_named SimplifyPort.Simplify_primitive.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_pattern Bound_var Debuginfo
  Downwards_acc Downwards_env Flambda Flambda2_types Flambda_kind
  Flambda_primitive Name Name_mode Or_invalid Removed_operations
  Simple Simplified_named Simplify_common Simplify_named_result
  Simplify_primitive Simplify_primitive_result Specialization_cost
  Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSubkindSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel FlambdaPrimitiveSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypingEnv FlambdaTypingEnvInvariantSpec
  FlambdaMeetSpec.
From SimplifyPortAgainstModel Require Export
  SimplifyPrimitiveBinaryBindsSpec.
Import ListNotations.

(* Short names: the file of the text, and the declared module of the
   results. *)
Module SN := SimplifyPort.Simplify_named.
Module SNR := SimplifyPort.decl.Simplify_named_result.

(* ======================================================================== *)
(* 1. Two declared functions run as their texts                             *)
(* ======================================================================== *)

Record named_texts (X : expr_readings) : Prop := {
  (* [Simplify_primitive.simplify_primitive] runs as its text. THE TEXT
     IS THE WHOLE FUNCTION, for a primitive of every arity, with the
     functions of the file that it calls. *)
  (* ASSUMED. Text: Simplify_primitive.v 153 to 339, with 46 to 150;
     the original: simplify/simplify_primitive.ml 23 to 235.
     MAY FAIL IF the text no longer follows the original (the Git blob in
     its head).
     Tested: the compiler's function and the OCaml extracted from the
     text on 199 inputs (8 nullary primitives, 35 unary, 144 binary, 4
     ternary, 3 quaternary, 5 variadic): the two agree on each (on 1
     neither returns); the control (the extracted function on the
     next primitive) differs on 186 of 199. *)
  text_simplify_primitive :
    forall (dacc : DA.t) (prim : P.t) (dbg : Debuginfo.t) (x : Bound_var.t),
      runs_as_text
        (SimplifyPort.decl.Simplify_primitive.simplify_primitive dacc prim
           dbg x)
        (fun r => r)
        (SimplifyPort.Simplify_primitive.simplify_primitive dacc prim dbg x);
  (* [DE.map_specialization_cost] runs as its text. *)
  (* ASSUMED. Text: env/Downwards_env.v 2291 to 2295; the original:
     simplify/env/downwards_env.ml 892 to 894.
     MAY FAIL IF the reading of the declared type as the text's record
     is not the compiler's value field for field, or if the text no
     longer follows the original (the Git blob in its head).
     Tested: on 56 inputs (8 environments; 7 functions, of which one
     raises): the two agree on each (on 8 neither returns); the
     control differs on 8 of 8. *)
  text_de_map_specialization_cost :
    forall
      (f : SimplifyPort.decl.Specialization_cost.t ->
           M SimplifyPort.decl.Specialization_cost.t)
      (denv : SimplifyPort.decl.Downwards_env.t),
      runs_as_text
        (SimplifyPort.decl.Downwards_env.map_specialization_cost f denv)
        (de_text X)
        (SimplifyPort.env.Downwards_env.map_specialization_cost f
           (de_text X denv))
}.

(* ======================================================================== *)
(* 2. The result that [simplify_named] makes                                *)
(* ======================================================================== *)

Record named_results : Prop := {
  (* Of what [Simplify_named_result.create] returns,
     [bindings_to_place] returns the list of the one binding given. *)
  (* ASSUMED. Read: simplify/simplify_named_result.ml 25 to 31 (the
     record is made of the accumulator and of the list of the one
     binding) and 61 (the getter is the field).
     Tested: on 2400 inputs (6 accumulators; 400 bindings that
     [simplify_named] answered, EACH A [Keep_binding]: no
     [Delete_binding] was tried): the list is the one binding given;
     the control (what [create_empty] returns) fails. *)
  created_bindings :
    forall (dacc : DA.t)
      (binding : SimplifyPort.decl.Simplified_named.binding_to_place),
      if_returns (SNR.create dacc binding)
        (fun result =>
           if_returns (SNR.bindings_to_place result)
             (fun bindings => bindings = [binding]));
  (* Of what it returns, [dacc] returns the accumulator given. *)
  (* ASSUMED. Read: simplify/simplify_named_result.ml 25 to 31 and 56.
     Tested: on the same 2400 inputs: the accumulator is the one
     given; the control (what [with_dacc] returns) fails. *)
  created_dacc :
    forall (dacc : DA.t)
      (binding : SimplifyPort.decl.Simplified_named.binding_to_place),
      if_returns (SNR.create dacc binding)
        (fun result =>
           if_returns (SNR.dacc result) (fun dacc' => dacc' = dacc))
}.

(* ======================================================================== *)
(* 3. The premises on what the calls return                                 *)
(* ======================================================================== *)

(* THE PATTERN BINDS THE ONE VARIABLE [x] AT THE NORMAL NAME MODE: the
   name mode of the pattern is one that [Name_mode.is_normal] answers
   true of, and [Bound_pattern.must_be_singleton] returns [x]. *)
Definition pattern_binds (pattern : SimplifyPort.decl.Bound_pattern.t)
    (x : Bound_var.t) : Prop :=
  if_returns (SimplifyPort.decl.Bound_pattern.name_mode pattern)
    (fun mode =>
       if_returns (SimplifyPort.decl.Name_mode.is_normal mode)
         (fun normal => normal = true))
  /\ if_returns (SimplifyPort.decl.Bound_pattern.must_be_singleton pattern)
       (fun v => v = x).

(* THE TWO NESTS OF SimplifyPrimitiveBinaryBindsSpec.v, of the
   accumulator and of the debugging information that
   [simplify_primitive] is given: the accumulator that [DA.map_denv]
   returns where the cost of specialization of the primitive is noted,
   and what [DE.add_inlined_debuginfo] returns of its environment. *)
Definition primitive_premises (R : readings) (X : expr_readings)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (good good' : Typing_env.t -> static_env -> env -> Prop) (dacc : DA.t)
    (prim : P.binary_primitive) (o1 o2 : Simple.t) (dbg : Debuginfo.t)
    (x : Bound_var.t) (tenv : Typing_env.t) (x_m : variable)
    (o1_m o2_m : simple) : Prop :=
  if_returns
    (SimplifyPort.decl.Downwards_acc.map_denv dacc
       (SimplifyPort.decl.Downwards_env.map_specialization_cost
          (SimplifyPort.decl.Specialization_cost.add_prim x
             (P.Binary prim o1 o2))))
    (fun dacc1 =>
       if_returns (SimplifyPort.decl.Downwards_acc.denv dacc1)
         (fun denv1 =>
            if_returns
              (SimplifyPort.decl.Downwards_env.add_inlined_debuginfo denv1
                 dbg)
              (fun dbg1 =>
                 cse_finds_nothing dacc1 prim o1 o2
                 /\ premises_after_cse R X var_of good good' dacc1 prim o1
                      o2 dbg1 x tenv x_m o1_m o2_m))).

(* ======================================================================== *)
(* 4. What the answer gives the [Let]                                       *)
(* ======================================================================== *)

(* [d] is the defining expression of the [Let] as the model has it,
   [x_m] its variable and [kind] its kind; [pattern] and [original]
   are the pattern and the defining expression that [simplify_named]
   was given. AN ANSWER THAT IS REWRITTEN IS REJECTED. *)
Definition named_binds (R : readings)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (x_m : variable) (kind : flambda_kind) (tenv : Typing_env.t) (d : named)
    (pattern : SimplifyPort.decl.Bound_pattern.t) (original : Named.t)
    (answer :
       SimplifyPort.decl.Simplified_named.or_rewritten
         (SimplifyPort.decl.Or_invalid.t SNR.t
          * SimplifyPort.decl.Removed_operations.t))
    : Prop :=
  match answer with
  | SimplifyPort.decl.Simplified_named.Rewritten _ => False
  | SimplifyPort.decl.Simplified_named.Simplified (outcome, _) =>
    match outcome with
    | SimplifyPort.decl.Or_invalid.Invalid => never_runs tenv d
    | SimplifyPort.decl.Or_invalid.Ok named_result =>
      if_returns (SNR.bindings_to_place named_result)
        (fun bindings =>
           exists (sn : SimplifyPort.decl.Simplified_named.t) (d' : named),
             bindings
             = [SimplifyPort.decl.Simplified_named.Keep_binding pattern sn
                  (Some original)]
             /\ result_term_reads R
                  (SimplifyPort.decl.Simplified_named.named sn) d'
             /\ runs_as tenv d d')
      /\ if_returns (SNR.dacc named_result)
           (fun dacc' =>
              exists tenv' : Typing_env.t,
                accumulator_reads R dacc' tenv'
                /\ let_starts good good' tenv x_m kind d tenv')
    end
  end.

(* BY WHAT THE PRIMITIVE READS AS ([binary_primitive_reads],
   SimplifyResultBindsSpec.v: the arithmetic and the comparison of
   tagged immediates, physical equality): [named_binds] of the model's
   term of the primitive on the two arguments, at the kind of its
   results. OF A PRIMITIVE THAT DOES NOT READ NOTHING IS SAID. *)
Definition named_binary_answer (R : readings)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (prim : P.binary_primitive) (o1_m o2_m : simple) (x_m : variable)
    (tenv : Typing_env.t) (pattern : SimplifyPort.decl.Bound_pattern.t)
    (original : Named.t)
    (answer :
       SimplifyPort.decl.Simplified_named.or_rewritten
         (SimplifyPort.decl.Or_invalid.t SNR.t
          * SimplifyPort.decl.Removed_operations.t))
    : Prop :=
  match binary_primitive_reads prim with
  | Some prim_m =>
    named_binds R good good' x_m
      (FlambdaPrimitiveLawsSpec.result_kind_of_binary_primitive prim_m) tenv
      (binary_term prim_m o1_m o2_m) pattern original answer
  | None => True
  end.

(* ======================================================================== *)
(* 5. The statement                                                         *)
(* ======================================================================== *)

(* The defining expression is the primitive [prim] on the two simples
   [o1] and [o2], which read as [o1_m] and [o2_m], with the debugging
   information [dbg]; the pattern binds the variable [x], which reads
   as [x_m]. [simplify_function_body] is the function that
   [simplify_named] passes to the sets of closures: nothing is asked of
   it. *)
Definition simplify_named_binary_binds_statement : Prop :=
  forall (R : readings) (Q : result_readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option name)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    numbers R -> sets R -> lists -> makers R -> provers R ->
    comparisons R -> results Q -> result_makers R Q ->
    accumulator R -> physical_equality R -> unary_makers R ->
    texts X -> binding_texts X -> definitions R name_of var_of kind_of ->
    environments R name_of subkind_of -> result_flags -> alias_types R ->
    simples R -> primitive_texts X -> primitive_checks kind_of ->
    SimplifyPort.contracts.Port_monad.mk_ref_holds ->
    SimplifyPort.contracts.Port_monad.set_holds ->
    SimplifyPort.contracts.List.iter_is_its_text ->
    writes_no_reference -> library -> named_texts X -> named_results ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : DA.t) (pattern : SimplifyPort.decl.Bound_pattern.t)
      (prim : P.binary_primitive) (o1 o2 : Simple.t) (dbg : Debuginfo.t)
      (simplify_function_body :
         SimplifyPort.decl.Simplify_common.simplify_function_body)
      (x : Bound_var.t) (tenv : Typing_env.t) (o1_m o2_m : simple)
      (x_m : variable),
      accumulator_reads R dacc tenv ->
      simple_reads R o1 o1_m ->
      simple_reads R o2 o2_m ->
      Typing_env.mem_simple (Some Name_mode.normal) tenv o1_m = true ->
      Typing_env.mem_simple (Some Name_mode.normal) tenv o2_m = true ->
      types_well_formed tenv ->
      pattern_binds pattern x ->
      bound_variable_reads var_of x x_m ->
      primitive_premises R X var_of good good' dacc prim o1 o2 dbg x tenv
        x_m o1_m o2_m ->
      if_returns
        (SN.simplify_named dacc pattern
           (SimplifyPort.decl.Flambda.Prim (P.Binary prim o1 o2) dbg)
           simplify_function_body)
        (fun answer =>
           named_binary_answer R good good' prim o1_m o2_m x_m tenv pattern
             (SimplifyPort.decl.Flambda.Prim (P.Binary prim o1 o2) dbg)
             answer).
