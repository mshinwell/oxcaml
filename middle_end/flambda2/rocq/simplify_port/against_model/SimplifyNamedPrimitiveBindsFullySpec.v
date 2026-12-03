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

(* [simplify_named] AT A PRIMITIVE OF ANY ARITY, IN THE FORM WITH MORE
   ([named_binds_fully], SimplifyBindsFullySpec.v), WHERE THE BINDING
   IS KEPT AS THE RESULT OF [simplify_primitive] HAS IT: one statement
   of [simplify_named] of Simplify (Simplify_named.v), where the
   defining expression is a primitive and the pattern binds one
   variable at the normal name mode. IT COVERS the flag [try_reify]
   false, and the flag true where reification keeps the term and the
   accumulator given. THE CASE WHERE REIFICATION ANSWERS ANOTHER
   SIMPLE OR INVALID IS NOT HERE: the premise shuts it out.

   [simplify_primitive] IS TAKEN AS A DECLARED CALL. Nothing here says
   that it runs as its text, and no theorem about it is used: WHAT ITS
   RESULT IS, IS A PREMISE ([primitive_calls], with what is asked of
   the result at its end). So the statement is of a primitive of
   every arity, and a theorem about one primitive has to give that
   premise for it. THE STATEMENT ITSELF IS ABOUT NO PRIMITIVE.

   REACH: reach not shown. No run was looked at for this statement.

   THE CONCLUSION: [named_binds_fully] at the reading [rd] given, with
   the accumulator that [simplify_named] was given. IF [simplify_named]
   RETURNS, the answer is not [Rewritten], and
   - it is Invalid, and, from a start under [tenv], no run of [d]
     that is in range gives a value of the kind ([named_no_value]);
     or
   - it is a result [Ok], of which TWO DECLARED GETTERS are read, each
     if it returns. [bindings_to_place] returns ONE binding, which
     keeps the pattern given, with the defining expression given as
     its original and a term that reads by [rd] as SOME [d'] that
     does as [d] does ([named_as]), and whose free names read as the
     free variables of [d']. [dacc] returns an accumulator that keeps
     the one given under [kept] and reads as ONE environment that
     keeps [tenv] ([typing_env_kept]), under which what may occur in
     terms under [tenv] may ([terms_kept]), and that follows the
     [Let] with a list of outer places kept, for every list that
     [tenv] knows ([let_starts_all]).
   All of that is what the premise says of the result of
   [simplify_primitive]: THIS THEOREM CARRIES IT TO THE ANSWER, and
   adds that [kept] holds from the accumulator given to
   [simplify_named].

   WHAT THE TEXT DOES there (Simplify_named.v 143 to 244, the case of
   a primitive, and 401 to 425), and what the proof has of each step.
   1. The pattern is at the normal mode, and is one variable (a
      premise, [pattern_binds] of SimplifyNamedBinaryBindsSpec.v, on
      the declared calls).
   2. The cost of specialization is noted in the accumulator
      ([DA.map_denv] with [DE.map_specialization_cost]): it changes
      the accumulator and not its typing environment (two claims of
      text, REPEATED here, and a proof). So the accumulator that
      [simplify_primitive] is given reads as [tenv]; and [kept]
      holds from the accumulator given to it (the closure
      [kept_by_map_denv] of SimplifyBindsFullySpec.v, a premise).
   3. The debugging information is completed (a declared call;
      nothing is needed of it).
   4. The DECLARED [simplify_primitive] is called. The premise says
      what its result is.
   5. A result that is rewritten is rejected ([result_binds_fully]
      is false of it). A result that is Invalid gives the answer
      Invalid. For a result with a term: where the checks of
      invariants are on and the variable is not in the environment
      of the result, THE COMPILER STOPS WITH A FATAL ERROR. The
      statement is of a call that returns ([if_returns]): it holds
      of that run, and says nothing of it.
   6. THE FLAG FALSE: the binding is kept as the result has it
      ([Simplify_named_result.create]).
   7. THE FLAG TRUE. The text asks [P.only_generative_effects] of the
      primitive and, where that answers true, [Name_mode.is_normal]
      of the name mode of the variable: that is the flag
      [allow_lifting]. It asks [P.result_kind'] of the primitive. It
      calls the DECLARED [try_to_reify]. It makes the binding of
      what that returns by the declared [Or_invalid.map]. The proof
      has: that the declared [try_to_reify] runs as its text (a
      claim); that the text returns the term and the accumulator
      given, by the theorem of SimplifyReifyKeepsSpec.v (THE FIRST
      WAY ONLY: the premise [reifies_by_keeping] is what that
      theorem asks of the calls); what [Or_invalid.map] returns, by
      its claims.
   8. [simplify_named] counts the operations removed (a function of
      the text, of which nothing is needed) and returns. A fatal
      error under its handler is raised again (the group [library]).

   EACH CLAIM IS ASSUMED, NOT PROVED. The groups [texts], [library]
   (SimplifyExprContractsSpec.v: a fatal error that is raised again
   is raised) and [named_results] (SimplifyNamedBinaryBindsSpec.v,
   whole: what the two getters return of what
   [Simplify_named_result.create] returns); and three small groups.
   - [cost_texts], 2 fields, REPEATED word for word from two groups
     of other units ([primitive_texts], [named_texts]), so that this
     statement takes no group that says that [simplify_primitive]
     runs as its text.
   - [reification_text], 1 field, NEW: the declared [try_to_reify]
     runs as its text. Compared at real calls of runs (its line of
     evidence).
   - [or_invalid_map], 2 fields, NEW
     (SimplifyOrInvalidMapContractsSpec.v): what the declared
     [Or_invalid.map] returns. Tested on inputs built by hand (their
     lines of evidence). OF THE TWO, WHAT THIS STATEMENT SAYS NEEDS
     THE FIRST ONLY (of [Ok]): by the first way reification never
     returns Invalid. The group is taken whole, and the proof uses
     the second where it steps through the text for an answer
     Invalid of [try_to_reify], which does not come.

   THE PREMISES.
   - [kept] is transitive, and is kept by [DA.map_denv] with a
     function that keeps the typing environment.
   - The accumulator reads as [tenv]; the pattern binds the variable
     at the normal mode ([pattern_binds]).
   - [primitive_calls]: a nest on the declared calls of the text up
     to [simplify_primitive], which ends in what is asked of its
     result: [result_binds_fully] at [rd], with the accumulator that
     [simplify_primitive] is given, AND that the result does not ask
     for reification ([does_not_reify]) or reifies by keeping
     ([reifies_by_keeping], SimplifyReifiesSpec.v). Each call is
     asked at every fuel and in every state: IT IS NOT ONE TRACE OF
     ONE RUN.

   WHERE THE FIRST WAY HOLDS, the answers of [T.reify] are those
   after which the text keeps the pair (the head of
   SimplifyReifyKeepsSpec.v says which, with the counts at real
   calls). [reifies_by_keeping] IS NEW WITH THIS UNIT
   (SimplifyReifiesSpec.v): no landed theorem about a primitive
   concludes it. The landed theorems that say something of the flag
   of a result conclude that it is false ([does_not_reify]), which
   the premise takes too.

   NOT COVERED: a result with the flag true of which reification
   answers another simple or Invalid, or lifts a constant; a
   [Rewritten] result; a pattern at another name mode or that is not
   one variable; a defining expression that is no primitive. NOT
   SAID: that [simplify_named] returns; which operations it counts as
   removed; of which primitive the premise holds. The limits of
   every theorem over the contracts are in the head of
   SimplifyContractsSpec.v.

   This file is to be reviewed: the two groups, the definition and
   the statement. The proofs are in
   SimplifyNamedPrimitiveBindsFullyProofs.v. This file follows no
   file of the compiler: it names the functions of the Rocq text of
   Simplify and of its declarations, and writes out none of them. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_named SimplifyPort.lifting.Reification.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_pattern Bound_var Debuginfo
  Downwards_acc Downwards_env Flambda Flambda2_types Flambda_kind
  Flambda_primitive Name Name_mode Or_invalid Reification
  Removed_operations Simple Simplified_named Simplify_common
  Simplify_named_result Simplify_primitive Simplify_primitive_result
  Specialization_cost Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaMeetSpec.
From SimplifyPortAgainstModel Require Export SimplifyReifiesSpec
  SimplifyOrInvalidMapContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. Three declared functions run as their texts                           *)
(* ======================================================================== *)

(* THE TWO TEXTS BY WHICH THE COST OF SPECIALIZATION IS NOTED. Each
   field REPEATS, word for word, a field of a group of another unit,
   so that this unit takes no group that says that
   [simplify_primitive] runs as its text. *)
Record cost_texts (X : expr_readings) : Prop := {
  (* REPEATED: [DA.map_denv] runs as its text. *)
  (* ASSUMED. It is [text_da_map_denv] of the group [primitive_texts]
     (SimplifyPrimitiveBinaryBindsSpec.v), word for word. Text:
     env/Downwards_acc.v 234 to 237; the original:
     simplify/env/downwards_acc.ml 122. Tested: said there. *)
  map_denv_is_its_text :
    forall (dacc : SimplifyPort.decl.Downwards_acc.t)
      (f : SimplifyPort.decl.Downwards_env.t ->
           M SimplifyPort.decl.Downwards_env.t),
      runs_as_text (SimplifyPort.decl.Downwards_acc.map_denv dacc f)
        (da_text X)
        (SimplifyPort.env.Downwards_acc.map_denv (da_text X dacc) f);
  (* REPEATED: [DE.map_specialization_cost] runs as its text. *)
  (* ASSUMED. It is [text_de_map_specialization_cost] of the group
     [named_texts] (SimplifyNamedBinaryBindsSpec.v), word for word.
     Text: env/Downwards_env.v 2291 to 2295; the original:
     simplify/env/downwards_env.ml 892 to 894. Tested: said there. *)
  map_specialization_cost_is_its_text :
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

Record reification_text : Prop := {
  (* [Reification.try_to_reify] runs as its text. THE TEXT IS THE
     WHOLE FUNCTION, with the two functions of the file that it calls
     where it lifts a constant. *)
  (* ASSUMED. Text: lifting/Reification.v 282 to 342, with 47 to 279;
     the original: simplify/lifting/reification.ml 19 to 199.
     MAY FAIL IF the text no longer follows the original (the Git blob
     in its head).
     Compared, on 27 November 2026, outside this tree, AT REAL CALLS:
     in runs of the compiler's Simplify on the 1021 units of the
     tree's tests that are files .fl (Simplify returns on 975 of
     them), at the first 12 calls of [try_to_reify] of each unit,
     the compiler's function and the OCaml extracted from the text,
     each in a process forked at the call, return the same bytes
     (what each returns, as Marshal writes it; both return at each
     call compared; the state after the call is not compared). AT
     THE DEFAULT FLAGS: at 4506 of the 4506 calls compared (of 6295
     calls; 838 units have a call compared). AT -O3: at 4624 of 4624
     (of 6597 calls).
     TWO CONTROLS, at the default flags, at the first 3 calls of
     each unit (2155 calls): with the first field of what the text
     returns replaced, the comparison shows a difference at 2155 of
     2155; with fresh names made first on the side of the text, it
     shows none at 2155 of 2155 (nothing returned there differs by a
     name made in the call). LIMITS: the tree of the test is not the
     tree of this commit (the text and its extracted file are the
     same bytes in both); both sides were given no debugging
     information, and a bound variable made again from the variable
     and its name mode; the extracted function calls the extracted
     texts, of the tree of the test, of what it calls, so the
     agreement is of all of them together; the counts outside this tree
     of the answers of [T.reify] (other runs, with the same numbers of
     calls: the head of SimplifyReifyBindsSpec.v) have no Invalid, so
     THE CASE OF INVALID IS NOT SHOWN TO BE COMPARED AT ANY CALL; one
     state at each call. *)
  text_try_to_reify :
    forall (dacc : DA.t) (dbg : Debuginfo.t)
      (term : SimplifyPort.decl.Simplified_named.t) (x : Bound_var.t)
      (kind : K.t) (allow_lifting : bool),
      runs_as_text
        (SimplifyPort.decl.Reification.try_to_reify dacc dbg term x kind
           allow_lifting)
        (fun out => out)
        (SimplifyPort.lifting.Reification.try_to_reify dacc dbg term x kind
           allow_lifting)
}.

(* ======================================================================== *)
(* 2. The premise on what the calls return                                  *)
(* ======================================================================== *)

(* WHAT IS ASKED OF THE DECLARED CALLS OF THE TEXT UP TO
   [simplify_primitive], in the order of the text (the form of
   [primitive_premises], SimplifyNamedBinaryBindsSpec.v, with the call
   of [simplify_primitive] in it): of the accumulator [dacc1] that
   [DA.map_denv] returns where the cost of specialization of the
   primitive is noted, IF IT READS AS [tenv] (the proof shows that it
   does); of what [DE.add_inlined_debuginfo] returns of its
   environment; and of what the DECLARED [simplify_primitive] returns
   of the two: [holds], of [dacc1] and of that result. Each call is
   asked at every fuel and in every state: IT IS NOT ONE TRACE OF ONE
   RUN. *)
Definition primitive_calls (R : readings) (dacc : DA.t) (prim : P.t)
    (dbg : Debuginfo.t) (x : Bound_var.t) (tenv : Typing_env.t)
    (holds : DA.t -> SPR.t -> Prop) : Prop :=
  if_returns
    (SimplifyPort.decl.Downwards_acc.map_denv dacc
       (SimplifyPort.decl.Downwards_env.map_specialization_cost
          (SimplifyPort.decl.Specialization_cost.add_prim x prim)))
    (fun dacc1 =>
       accumulator_reads R dacc1 tenv ->
       if_returns (SimplifyPort.decl.Downwards_acc.denv dacc1)
         (fun denv1 =>
            if_returns
              (SimplifyPort.decl.Downwards_env.add_inlined_debuginfo denv1
                 dbg)
              (fun dbg1 =>
                 if_returns
                   (SimplifyPort.decl.Simplify_primitive.simplify_primitive
                      dacc1 prim dbg1 x)
                   (holds dacc1)))).

(* ======================================================================== *)
(* 3. The statement                                                         *)
(* ======================================================================== *)

(* The defining expression is the primitive [prim], of any arity, with
   the debugging information [dbg]; [d] is what it is in the model,
   [x_m] the variable of the [Let] and [kind] its kind; the pattern
   binds the variable [x]. [simplify_function_body] is the function
   that [simplify_named] passes to the sets of closures: nothing is
   asked of it. *)
Definition named_primitive_keeps_fully_statement : Prop :=
  forall
    (rd : SimplifyPort.decl.Simplified_named.simplified_named -> named ->
          Prop)
    (R : readings) (X : expr_readings) (U : up_readings),
    texts X -> library -> named_results -> cost_texts X ->
    reification_text -> or_invalid_map ->
    forall (kept : DA.t -> DA.t -> Prop)
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : DA.t) (pattern : SimplifyPort.decl.Bound_pattern.t)
      (prim : P.t) (dbg : Debuginfo.t)
      (simplify_function_body :
         SimplifyPort.decl.Simplify_common.simplify_function_body)
      (x : Bound_var.t) (tenv : Typing_env.t) (x_m : variable)
      (kind : flambda_kind) (d : named),
      (forall dacc1 dacc2 dacc3 : DA.t,
         kept dacc1 dacc2 -> kept dacc2 dacc3 -> kept dacc1 dacc3) ->
      kept_by_map_denv X kept ->
      accumulator_reads R dacc tenv ->
      pattern_binds pattern x ->
      primitive_calls R dacc prim dbg x tenv
        (fun (dacc1 : DA.t) (r : SPR.t) =>
           result_binds_fully rd U kept good good' R x_m kind tenv d dacc1
             r
           /\ (does_not_reify r \/ reifies_by_keeping prim x r)) ->
      if_returns
        (SN.simplify_named dacc pattern
           (SimplifyPort.decl.Flambda.Prim prim dbg) simplify_function_body)
        (fun answer =>
           named_binds_fully rd U kept R good good' x_m kind tenv d pattern
             (SimplifyPort.decl.Flambda.Prim prim dbg) dacc answer).
