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


(* [simplify_primitive] AT A BINARY PRIMITIVE GIVES THE [Let] WHAT ITS
   RULES TAKE: one statement of [simplify_primitive] of Simplify
   (Simplify_primitive.v), where the primitive is a binary one. It is
   the function that calls the dispatcher of the binary primitives
   (SimplifyBinaryPrimitiveBindsSpec.v). THE CONCLUSION IS THAT OF THE
   DISPATCHER ([binary_binds_answer], a table by the primitive), SAID
   OF THE MODEL'S TERM OF THE PRIMITIVE ON THE TWO ARGUMENTS OF THE
   TERM: the arguments that the term has, and not the canonical
   elements that Simplify puts for them.

   WHAT THE TEXT DOES at a binary primitive (Simplify_primitive.v, the
   lines 120 to 136 of the original).
   1. It reads the name mode of the variable of the result.
   2. It simplifies each argument ([S.simplify_simple], a declared
      call): the answer is the type of the argument and its canonical
      element.
   3. It asks which kinds the primitive takes
      ([P.args_kind_of_binary_primitive]) and tests the kind of each
      type against them ([arg_kind_mismatch]). WHERE A KIND DIFFERS:
      under [Flambda_features.kind_checks ()] THE COMPILER STOPS WITH A
      FATAL ERROR, and the statement says nothing; where the checks are
      off the result is Invalid. Then the primitive has no value: the
      model's [kind_mismatch_never_runs]
      (FlambdaModelKindMismatchRunsSpec.v).
   4. It puts the canonical elements for the arguments, and looks the
      primitive up among the common subexpressions ([try_cse]). Where
      none is found it MAY record the primitive there: it records one
      that is eligible, and otherwise returns the accumulator
      unchanged. The accumulator may change; its typing environment
      does not.
   5. It calls the dispatcher of the binary primitives
      ([Simplify_binary_primitive.simplify_binary_primitive], a
      declared call), with the accumulator that step 4 returned.

   Under the readings, the seventeen groups of contracts of the
   dispatcher, the group [simples] (SimplifySimpleContractsSpec.v),
   two new groups of claims, below, and THE FOUR PREMISES OF THE
   THEOREM ABOUT [arg_kind_mismatch] (SimplifyArgKindMismatchSpec.v).
   AND UNDER ALL THE PREMISES OF THE STATEMENT.

   TWO NEW GROUPS OF CLAIMS, 8 CLAIMS. EACH IS ASSUMED, NOT PROVED, as
   the claims of SimplifyContractsSpec.v are. Each has a comment that
   begins ASSUMED. A file that a line of evidence names is under
   middle_end/flambda2/ of the tree of this commit, or under the
   folder of the Rocq text of Simplify.
   - [primitive_texts], 5 fields: five declared functions run as
     their texts ([runs_as_text], SimplifyExprContractsSpec.v). Two
     are functions of Simplify that have a theorem about their text:
     [simplify_simple] and the dispatcher. Three are the functions by
     which step 4 changes the accumulator.
   - [primitive_checks], 3 fields: the test of two kinds; the kinds
     that a binary primitive takes; physical equality of two simples.
   WHAT WAS TESTED, on 27 November 2026, outside this tree: each of
   the eight claims; none fails. The line of
   evidence of each says on which inputs. For a claim that a function
   runs as its text, the compiler's function was compared with the
   OCaml that the build extracts from the text, on the same inputs.
   LIMITS of that evidence: one OCaml state, the inputs tried, the
   extraction trusted. A test is no proof.

   THE TEST OF THE KINDS, BY A THEOREM. What an answer of
   [arg_kind_mismatch] means is the theorem [arg_kind_mismatch_answer]
   of SimplifyArgKindMismatchSpec.v, a statement about Simplify's own
   Rocq text: if the function answers that a kind differs, then for
   some argument of the list a run of the test of its kind returned
   that the two kinds differ; if it answers that none differs, then
   for every argument a run of the test returned that they are equal.
   A run that returns is [returned]: with some fuel, from some state.
   THAT THEOREM IS UNDER FOUR PREMISES, WHICH THE STATEMENT OF THIS
   FILE TAKES AS IT HAS THEM, and which are claims: three contracts of
   the kit of the text (contracts/Port_monad.v, [mk_ref_holds] and
   [set_holds]: a read of a reference after it is made or written
   returns the value; contracts/List.v, [iter_is_its_text]: [List.iter]
   runs as its text) and one group of claims about the compiler,
   [writes_no_reference], 3 fields: of each call of a test, a
   reference that holds a value holds it still when the call has
   returned or raised (it is not that the call writes nothing). That
   file says what each is, and its evidence. WHAT [arg_kind_mismatch]
   ANSWERS IS NOT ASSUMED HERE: it is that theorem. The claims that a
   function runs as its text, and the contracts of the kit, remain
   assumptions.
   - THE FALLBACK, IF ONE OF THE FOUR IS FOUND FALSE IN A CASE, is
     written here: the premise [mismatch_not_found], that the function
     answers that no kind differs. With that premise in the place of
     the four, the theorem leaves out more: A RUN ON WHICH A KIND
     DIFFERS IS NOT COVERED; the model's [kind_mismatch_never_runs] is
     not used; [premises_after_cse] loses its last hypothesis, so the
     two premises of the arithmetic on the kinds of the types are
     asked of a caller; the fields [kinds_equal] and
     [binary_arg_kinds] are not used. THE STATEMENT OF THIS FILE DOES
     NOT TAKE THAT PREMISE.

   THE PREMISES.
   - The accumulator reads as [tenv]; the two arguments of the term
     read as [o1_m] and [o2_m], and the model's environment has each
     at the normal mode (the premise of SimplifySimpleSpec.v: Simplify
     does not test it).
   - The types of the environment are well formed
     ([types_well_formed]): with [argument_typed] it gives the two
     premises [well_formed_input] of the dispatcher.
   - The variable of the result reads as [x_m] AT THE NORMAL MODE
     ([bound_variable_reads]).
   - [cse_finds_nothing]: NOT COVERED, EVERY PRIMITIVE THAT THE COMMON
     SUBEXPRESSIONS HAVE. HOW OFTEN SIMPLIFY ON A TERM FINDS ONE IS NOT
     KNOWN: no count of that exists (on the test calls below, on
     states built by hand, the check that [apply_cse] answers none
     failed on 1 of 7512). It is a premise in the nested form,
     of every fuel and every state at each call, AND NOT OF ONE RUN:
     under what the two calls of [S.simplify_simple] return,
     [apply_cse] of the text answers none.
   - [premises_after_cse]: THE PREMISES OF THE CASE OF THE DISPATCHER
     ([binary_binds_premises]), ASKED OF WHAT THE CALLS RETURN. It is a
     nest of premises on what each call returns, each at every fuel
     and in every state: for whatever the two calls of
     [S.simplify_simple] return, for whatever accumulator [try_cse]
     then returns, the premises of the case hold of that accumulator,
     of the two canonical elements and of the two types. IT IS NOT ONE
     TRACE OF ONE RUN. They are asked only for readings of what was
     returned that the theorem itself has shown: each type is the
     type of its argument, each simple its canonical element, and
     each type is of the kind that the primitive takes. So the
     arithmetic's two premises on the kinds are given, and not asked.
     Among them, by the case: [binds_premises], for the model's term
     AT THE CANONICAL ELEMENTS; [recovers_nothing]; the 64-bit width
     and the numbers that fit.
   THAT THE ENVIRONMENT FITS ([typing_env_fits], in [binds_premises])
   IS SHOWN BY NO THEOREM HERE.

   REACH: SAYS NOTHING OF THE COMPILER AS STATED: it assumes
   [make_constant_of_number] and [make_zero] of [makers];
   [make_naked_constant] of [result_makers]; [make_bool_constant] of
   [physical_equality]; [num_minus_one] of [numbers], which cannot all
   hold of the compiler, with no condition on the reading (README.md,
   the section CLAIMS THAT DO NOT HOLD OF THE COMPILER).

   ON RUNS: reach not shown (the parts of the premises that a run can
   decide hold together on states built by hand, in calls of
   [simplify_primitive] and not in a run of Simplify on a term:
   t55_witness_primitive.txt, outside this tree).

   WITNESSES THAT PREMISES CAN HOLD, OF THE MODEL'S SIDE. A WITNESS OF
   THE SIDE ON CALLS, AND ONE OF ALL THE PREMISES TOGETHER, IS NOT YET
   ESTABLISHED.
   - The premises that are about the model (the model's side of
     [binds_premises], the types of the environment, each argument at
     the normal mode): PROVED TOGETHER of two closed instances, in
     SimplifyBindsWitnessSpec.v, with a property of valuations for
     which [good_valid] and [good_kept_by_binding] are theorems.
   - The premises on what calls return ([cse_finds_nothing], the nest
     of [premises_after_cse]): PARTS OF THEM SEEN ON TEST CALLS, which
     are calls of the function on states built by hand, and not runs
     of Simplify on a term.
     Tested, outside this tree, on 27 November 2026: 7512 calls of
     [simplify_primitive] (2 accumulators, the 24 primitives that
     read, two simples of the kind of values from a pool of 12 or 13).
     The two calls of [S.simplify_simple] returned on all; the call of
     [apply_cse] answered none on 7511; ON 7491 TEST CALLS, AT ONCE,
     the call of [apply_cse] answered none, [try_cse] answered an
     accumulator, every part of [premises_after_cse] that a call can
     decide held of it, and [simplify_primitive] returned. THAT IS NOT
     [cse_finds_nothing] NOR [premises_after_cse], which are of every
     fuel and every state. The 21 others: 20 where a comparison is
     recovered, and 1 where the check that [apply_cse] answers none
     failed (the test seeds there a primitive that the common
     subexpressions have; ITS OUTPUT DOES NOT TELL A HIT FROM AN
     EXCEPTION).
     DECIDED IN PART ONLY: [typing_env_fits] (not that the levels
     agree, nor that the aliases are kinded) and [binding_keeps] (of
     the one type that the function gave on the call). NOT FOR A TEST
     CALL: [good_valid] and [good_kept_by_binding]. [apply_cse] and
     [try_cse] are not exported by the compiler's file: the test ran
     the compiler's lines, copied by a script.
     TEST CALLS, HOWEVER MANY, DO NOT PROVE A PREMISE THAT IS OF EVERY
     FUEL AND EVERY STATE: they show that the parts of it that a call
     can decide held on the calls tried.

   NOT COVERED: a primitive that the common subexpressions have (the
   result is then made by [try_cse], with the flag [try_reify] true);
   a variable of the result at another name mode than the normal one;
   every binary primitive that the table of the dispatcher does not
   cover; what the dispatcher's theorem does not cover
   ([recover_comparison_primitive] answering a primitive).
   NOT HERE: [simplify_primitive] at a primitive that is not binary.
   NOT SAID: that [simplify_primitive] returns; what the caller does
   with the result. The limits of every theorem over the contracts are
   in the head of SimplifyContractsSpec.v.

   The proof is in SimplifyPrimitiveBinaryBindsProofs.v. This file
   follows no file of the compiler: it names the functions of the Rocq
   text of Simplify, and writes out none of them. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive SimplifyPort.Simplify_primitive
  SimplifyPort.Simplify_simple.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive Name
  Name_mode Simple Simplify_binary_primitive Simplify_primitive_result
  Simplify_simple Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSubkindSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel FlambdaPrimitiveSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypingEnv FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvRefinementSpec FlambdaMeetSpec
  FlambdaSimplifyPrimitivesSpec.
From SimplifyPortAgainstModel Require Export
  SimplifyBinaryPrimitiveBindsSpec SimplifySimpleContractsSpec
  SimplifyArgKindMismatchSpec.
Import ListNotations.

(* A short name of the file of the text. *)
Module SP := SimplifyPort.Simplify_primitive.

(* ======================================================================== *)
(* 1. Five declared functions run as their texts                            *)
(* ======================================================================== *)

Record primitive_texts (X : expr_readings) : Prop := {
  (* [Simplify_simple.simplify_simple] runs as its text. *)
  (* ASSUMED. Text: Simplify_simple.v 74 to 83; the original:
     simplify/simplify_simple.ml 38 to 45.
     MAY FAIL IF the text no longer follows the original (the Git blob in
     its head).
     Tested: the compiler's function and the OCaml extracted from the
     text on 468 inputs (13 accumulators, 12 simples, 3 name modes):
     the two agree on each (on 180 of them neither returns); the
     control (the text on another simple) differs on 13 of 13. *)
  text_simplify_simple :
    forall (dacc : DA.t) (simple : Simple.t)
      (mode : SimplifyPort.decl.Name_mode.t),
      runs_as_text
        (SimplifyPort.decl.Simplify_simple.simplify_simple dacc simple mode)
        (fun answer => answer)
        (SimplifyPort.Simplify_simple.simplify_simple dacc simple mode);
  (* [Simplify_binary_primitive.simplify_binary_primitive] runs as its
     text. THE TEXT IS THE WHOLE DISPATCHER, with the functions of the
     file that it calls. *)
  (* ASSUMED. Text: Simplify_binary_primitive.v 2272 to 2304, with the
     functions of that file that it calls; the original:
     simplify/simplify_binary_primitive.ml 1241 to 1270.
     MAY FAIL IF the text no longer follows the original (the Git blob in
     its head).
     Tested: on 35383 inputs (3 accumulators; 210 primitives, of every
     constructor of a binary primitive; every pair of arguments of a
     pool that has the two kinds that the primitive takes, and for each
     primitive two pairs of another kind): the two agree on each (on 24
     of them neither returns); the control (the text on another
     operation) differs on 845 of 1111. The compiler answers a
     constant, a name, the primitive given, another primitive, or
     Invalid. NOT COMPARED: the inside of a value that is a
     function. *)
  text_simplify_binary_primitive :
    forall (dacc : DA.t) (original_prim : P.t) (prim : P.binary_primitive)
      (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
      (dbg : Debuginfo.t) (x : Bound_var.t),
      runs_as_text
        (SimplifyPort.decl.Simplify_binary_primitive.simplify_binary_primitive
           dacc original_prim prim arg1 arg1_ty arg2 arg2_ty dbg x)
        (fun r => r)
        (SimplifyPort.Simplify_binary_primitive.simplify_binary_primitive
           dacc original_prim prim arg1 arg1_ty arg2 arg2_ty dbg x);
  (* [DA.map_denv] runs as its text. *)
  (* ASSUMED. Text: env/Downwards_acc.v 234 to 237; the original:
     simplify/env/downwards_acc.ml 122.
     MAY FAIL IF the reading of the declared type as the text's record
     is not the compiler's value field for field, or if the text no
     longer follows the original (the Git blob in its head).
     Tested: on 78 inputs (13 accumulators; 6 functions, of which one
     raises): the two agree on each (on 13 of them neither returns);
     the control differs on 13 of 13. *)
  text_da_map_denv :
    forall (dacc : SimplifyPort.decl.Downwards_acc.t)
      (f : SimplifyPort.decl.Downwards_env.t ->
           M SimplifyPort.decl.Downwards_env.t),
      runs_as_text (SimplifyPort.decl.Downwards_acc.map_denv dacc f)
        (da_text X)
        (SimplifyPort.env.Downwards_acc.map_denv (da_text X dacc) f);
  (* [DA.merge_debuginfo_rewrite] runs as its text. *)
  (* ASSUMED. Text: env/Downwards_acc.v 729 to 740; the original:
     simplify/env/downwards_acc.ml 275 to 284.
     MAY FAIL IF: as the field before this one.
     Tested: on 288 inputs (16 accumulators, 6 simples, 3 debugging
     informations; 9 inputs have an earlier rewrite for the simple):
     the two agree on each; the control differs on 93 of 96. *)
  text_da_merge_debuginfo_rewrite :
    forall (dacc : SimplifyPort.decl.Downwards_acc.t) (bound_to : Simple.t)
      (dbg : Debuginfo.t),
      runs_as_text
        (SimplifyPort.decl.Downwards_acc.merge_debuginfo_rewrite dacc
           bound_to dbg)
        (da_text X)
        (SimplifyPort.env.Downwards_acc.merge_debuginfo_rewrite
           (da_text X dacc) bound_to dbg);
  (* [DE.add_cse] runs as its text. *)
  (* ASSUMED. Text: env/Downwards_env.v 1349 to 1370; the original:
     simplify/env/downwards_env.ml 610 to 626.
     MAY FAIL IF: as the field before this one.
     Tested: on 1320 inputs (11 environments, each another value; 8
     primitives that are eligible; 5 simples; 3 name modes): the two
     agree on each; the control differs on 88 of 88. *)
  text_de_add_cse :
    forall (denv : SimplifyPort.decl.Downwards_env.t)
      (prim : P.Eligible_for_cse.t) (bound_to : Simple.t)
      (mode : SimplifyPort.decl.Name_mode.t),
      runs_as_text
        (SimplifyPort.decl.Downwards_env.add_cse denv prim bound_to mode)
        (de_text X)
        (SimplifyPort.env.Downwards_env.add_cse (de_text X denv) prim
           bound_to mode)
}.

(* ======================================================================== *)
(* 2. The checks that [simplify_primitive] makes                            *)
(* ======================================================================== *)

(* [kind_of] is the reading of a kind of the compiler as the model's,
   an argument as in SimplifyBindingSpec.v. THE THREE FIELDS ARE ABOUT
   THE COMPILER AND ABOUT THE KIT. *)
Record primitive_checks (kind_of : K.t -> flambda_kind) : Prop := {
  (* [K.equal] answers true exactly of two kinds that read as one kind
     of the model. *)
  (* ASSUMED. Read: kinds/flambda_kind.ml 58 to 62 (a kind is one of
     four constructors) and 98 to 103 ([equal] is that [Stdlib.compare]
     of the two kinds answers 0). The model:
     rocq/terms/FlambdaKindModel.v, [flambda_kind], the same
     constructors. FALSE OF A READING THAT READS TWO KINDS OF THE
     COMPILER AS ONE.
     Tested: on 900 pairs (the 15 kinds of the compiler and a copy of
     each, each with each), with the reading of a kind constructor for
     constructor ([kind_of_compiler], SimplifyUnaryContractsSpec.v):
     none fails; the control (a reading that reads every naked number
     as one kind) fails on 528 of 900. *)
  kinds_equal :
    forall k1 k2 : K.t,
      if_returns (K.equal k1 k2)
        (fun same => same = true <-> kind_of k1 = kind_of k2);
  (* [P.args_kind_of_binary_primitive] of a primitive that reads
     ([binary_primitive_reads], SimplifyResultBindsSpec.v): the two
     kinds returned read as the kinds that the model's primitive
     takes. *)
  (* ASSUMED. Read: terms/flambda_primitive.ml 2040 to 2066. The
     model: rocq/semantics/FlambdaPrimitiveLawsSpec.v 437 to 446.
     Tested: on the 24 primitives that read (10 operations of the
     arithmetic and 12 comparisons of tagged immediates, 2 of physical
     equality), with the same reading of a kind: none fails; the
     control (the model's kinds of another primitive) fails on 24 of
     24. [binary_primitive_reads] was written again by hand in the
     test. *)
  binary_arg_kinds :
    forall (prim : P.binary_primitive)
      (prim_m : FlambdaPrimitiveModel.binary_primitive),
      binary_primitive_reads prim = Some prim_m ->
      if_returns (P.args_kind_of_binary_primitive prim)
        (fun kinds =>
           (kind_of (fst kinds), kind_of (snd kinds))
           = FlambdaPrimitiveLawsSpec.args_kind_of_binary_primitive prim_m);
  (* Physical equality of two simples answers true only of one
     simple. *)
  (* ASSUMED. The kit declares [phys_equal] and gives no rule for it
     (monad/real/Port_monad.v 562); the program that is extracted has
     the physical equality of OCaml for it (monad/id/Port_monad.v 318
     to 319), and two values that are one object are equal.
     Tested: on 100 pairs of simples (10 simples, the list made
     twice): none fails. The test runs the physical equality of OCaml,
     which the extracted program has in the place of [phys_equal]. *)
  same_simple :
    forall a b : Simple.t,
      if_returns (SimplifyPort.Port_monad.phys_equal a b)
        (fun same => same = true -> a = b)
}.

(* ======================================================================== *)
(* 3. The premises on what the calls return                                 *)
(* ======================================================================== *)

(* What the two calls of [S.simplify_simple] return for the two
   arguments, at the normal mode, has [holds]: of the type and the
   simple of the first, and of those of the second. A NEST: the second
   call is asked at every fuel and in every state, whatever the first
   returned. *)
Definition arguments_simplified (dacc : DA.t) (o1 o2 : Simple.t)
    (holds : T.t -> Simple.t -> T.t -> Simple.t -> Prop) : Prop :=
  if_returns
    (SimplifyPort.decl.Simplify_simple.simplify_simple dacc o1
       SimplifyPort.decl.Name_mode.normal)
    (fun answer1 =>
       if_returns
         (SimplifyPort.decl.Simplify_simple.simplify_simple dacc o2
            SimplifyPort.decl.Name_mode.normal)
         (fun answer2 =>
            holds (fst answer1) (snd answer1) (fst answer2) (snd answer2))).

(* NOT COVERED, A PRIMITIVE THAT IS FOUND AMONG THE COMMON
   SUBEXPRESSIONS: [apply_cse] of the text, asked of the primitive on
   the two simples that the calls returned, answers none. *)
Definition cse_finds_nothing (dacc : DA.t) (prim : P.binary_primitive)
    (o1 o2 : Simple.t) : Prop :=
  arguments_simplified dacc o1 o2
    (fun _ a1 _ a2 =>
       if_returns (SP.apply_cse dacc (P.Binary prim a1 a2))
         (fun found => found = None)).

(* THE PREMISES OF THE CASE OF THE DISPATCHER, of the accumulator that
   [try_cse] returns and of what the two calls returned. [o1_m] and
   [o2_m] are what the two arguments of the term read as. The premises
   are asked for the readings of what was returned that the theorem has
   shown: [ty1_m] is the type of [o1_m] and [arg1_m] its canonical
   element, likewise the second, and the two types are of the kinds
   that the model's primitive takes. *)
Definition premises_after_cse (R : readings) (X : expr_readings)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (good good' : Typing_env.t -> static_env -> env -> Prop) (dacc : DA.t)
    (prim : P.binary_primitive) (o1 o2 : Simple.t) (dbg : Debuginfo.t)
    (x : Bound_var.t) (tenv : Typing_env.t) (x_m : variable)
    (o1_m o2_m : simple) : Prop :=
  arguments_simplified dacc o1 o2
    (fun ty1 a1 ty2 a2 =>
       if_returns
         (SP.try_cse dacc dbg (P.Binary prim a1 a2)
            SimplifyPort.decl.Name_mode.normal x)
         (fun answer =>
            match answer with
            | SP.Applied _ => True
            | SP.Not_applied dacc' =>
              forall (prim_m : FlambdaPrimitiveModel.binary_primitive)
                (arg1_m arg2_m : simple) (ty1_m ty2_m : flambda_type),
                binary_primitive_reads prim = Some prim_m ->
                simple_reads R a1 arg1_m ->
                type_reads R ty1 ty1_m ->
                simple_reads R a2 arg2_m ->
                type_reads R ty2 ty2_m ->
                argument_type tenv o1_m ty1_m ->
                canonical_in_terms tenv o1_m arg1_m ->
                argument_type tenv o2_m ty2_m ->
                canonical_in_terms tenv o2_m arg2_m ->
                (FlambdaTypeGrammar.kind ty1_m, FlambdaTypeGrammar.kind ty2_m)
                = FlambdaPrimitiveLawsSpec.args_kind_of_binary_primitive prim_m ->
                binary_binds_premises R X var_of good good' dacc' prim a1
                  ty1 a2 ty2 x tenv x_m arg1_m arg2_m ty1_m ty2_m
            end)).

(* THE PREMISE OF THE FALLBACK, WHICH THE STATEMENT BELOW DOES NOT
   TAKE (the head says when it would, and what the theorem would then
   leave out): under what the two calls of [S.simplify_simple] return,
   and under the two kinds that [P.args_kind_of_binary_primitive]
   returns, [arg_kind_mismatch] of the text, on the two types and the
   two kinds, answers that no kind differs. *)
Definition mismatch_not_found (dacc : DA.t) (prim : P.binary_primitive)
    (o1 o2 : Simple.t) : Prop :=
  arguments_simplified dacc o1 o2
    (fun ty1 _ ty2 _ =>
       if_returns (P.args_kind_of_binary_primitive prim)
         (fun kinds =>
            if_returns
              (SP.arg_kind_mismatch (P.Binary prim o1 o2)
                 [(ty1, fst kinds); (ty2, snd kinds)])
              (fun mismatch => mismatch = false))).

(* ======================================================================== *)
(* 4. The statement                                                         *)
(* ======================================================================== *)

(* The primitive is [prim] on the two simples [o1] and [o2], which read
   as [o1_m] and [o2_m]; the variable of the result reads as [x_m].
   The conclusion is the dispatcher's, of the model's term on [o1_m]
   and [o2_m]. *)
Definition simplify_prim_binary_binds_statement : Prop :=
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
    writes_no_reference ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : DA.t) (prim : P.binary_primitive) (o1 o2 : Simple.t)
      (dbg : Debuginfo.t) (x : Bound_var.t) (tenv : Typing_env.t)
      (o1_m o2_m : simple) (x_m : variable),
      accumulator_reads R dacc tenv ->
      simple_reads R o1 o1_m ->
      simple_reads R o2 o2_m ->
      Typing_env.mem_simple (Some Name_mode.normal) tenv o1_m = true ->
      Typing_env.mem_simple (Some Name_mode.normal) tenv o2_m = true ->
      types_well_formed tenv ->
      bound_variable_reads var_of x x_m ->
      cse_finds_nothing dacc prim o1 o2 ->
      premises_after_cse R X var_of good good' dacc prim o1 o2 dbg x tenv
        x_m o1_m o2_m ->
      if_returns (SP.simplify_primitive dacc (P.Binary prim o1 o2) dbg x)
        (fun r : SPR.t =>
           binary_binds_answer R good good' prim o1_m o2_m x_m tenv r).
