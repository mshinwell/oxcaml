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

(* THE EXITS OF A BODY AT A JOIN, FOR VALUATIONS IN RANGE, WHERE THE
   JOIN BRINGS IN A VARIABLE THAT THE USES KNOW: the rule of
   FlambdaModelJoinInRangeSpec.v stated again with a premise on the
   answer of the join that asks less. About the model alone.

   THIS FILE NAMES THE MODEL ONLY. It imports
   FlambdaModelJoinInRangeSpec.v (for [valid_in_range_with] and
   [answer_in_range]), FlambdaModelJoinExitsSpec.v,
   FlambdaModelExitsSpec.v, FlambdaModelJoinOnRunsSpec.v and
   FlambdaModelJoinTargetRangeSpec.v (for
   [constants_of_definitions_in_range]).
   It names no function of the compiler: NO PREMISE IS ASKED OF A
   STATE OF THE COMPILER OR OF WHAT A CALL RETURNS.

   This file is to be reviewed: the definition and the two
   statements. The proofs are in FlambdaModelJoinInRangeUseProofs.v,
   which needs no review.

   WHY. The rule of FlambdaModelJoinInRangeSpec.v takes
   [answer_in_range], whose second part is: every variable that the
   target knows is known to the source or has a definition in the
   analysis. THAT PART FAILS OF THE MODEL'S OWN JOIN ON INSTANCES,
   computed and not proved, in no file of this tree: the join
   brings into the target, under its own name, a variable that the
   uses know and that the source does not know, and the analysis has
   no definition for it (the head of that file says what was computed
   and what was counted). So of such a join that rule says nothing.

   WHAT IS ASKED HERE IN ITS PLACE ([answer_in_range_at_uses]). The
   analysis describes the uses; and OF EACH USE THAT IS NOT BOTTOM:
   - the use knows every variable that the source knows;
   - every variable that the target knows is known to the source, OR
     TO THIS USE, or has a definition in the analysis;
   - every variable with a definition that the source does not know
     has a simple at this use ([kept_defined_at]), and a constant of
     a definition there is in range.
   OF A USE THAT IS BOTTOM THESE THREE THINGS ARE NOT ASKED
   ([answer_in_range] asks the first and the last of every use): the
   proof takes them of a use that a valuation satisfies strictly,
   and no valuation satisfies so a use that is bottom. THAT THE
   ANALYSIS DESCRIBES THE USES IS ASKED OF ALL THE USES, bottom or
   not.

   THE TWO STATEMENTS.
   - [in_range_gives_at_uses_statement]: [answer_in_range] gives
     [answer_in_range_at_uses]. So this rule says no less than the
     rule of FlambdaModelJoinInRangeSpec.v.
   - [joined_in_range_use_admit_statement]: that rule, word for
     word, with [answer_in_range_at_uses] in the place of
     [answer_in_range]. Its conclusion ([exits_admit],
     FlambdaModelExitsSpec.v) and its other premises are those that
     the head of that file says. The proof applies, at each use, the
     statement about one use of
     FlambdaModelJoinTargetRangeUseSpec.v
     ([target_valued_in_range_at_use_statement]).

   WHAT THE NEW PREMISE COVERS, AND WHAT IT DOES NOT.
   - A variable that the target knows, that the source does not know
     and that EVERY use that is not bottom knows: the second thing
     holds of it at each such use, with a definition or without.
   - A variable that the target knows, that the source does not
     know, that has no definition in the analysis and that SOME use
     that is not bottom does not know: the second thing FAILS at
     that use. So of a join that brings in a variable that some of
     its uses know and others do not, this rule says nothing either.
   - Whether a meet of the last phase of a join can define a variable
     of the target that no use knows is not known here; the second
     thing fails of such a variable, where it has no definition, at
     every use that is not bottom.

   WHAT WAS COMPUTED OF THE MODEL'S OWN JOIN, not proved, in no file
   of this tree (28 November 2026), on the inputs built by hand of
   the test that the head of FlambdaModelJoinInRangeSpec.v names.
   Where both of two uses know the variable (6 inputs): everything
   that [answer_in_range_at_uses] asks holds of the answer of the
   model's join on 6 of 6 (no use is bottom; the analysis has no
   definition there, so what is asked of definitions asks nothing).
   Where one of the two uses knows it (12 inputs): on the 4 on which
   the target knows the variable, the second thing fails at the other
   use, which is not bottom; on the 8 others everything holds, and
   the target does not know the variable.

   UNDER ALL THE PREMISES, as in FlambdaModelJoinInRangeSpec.v: THE
   JOIN HAS THE CONTRACT ON THE RUNS WITH VALUES ([join_guarantees_on]
   at [run_with_values]) IS A PREMISE, proved of no closed join that
   learns something; and what the contract gives of the valuation of
   the target gives [extra] of it ([target_good] at [extra]).

   WHICH JOIN. No join is named: the statement is of any target and
   analysis of which the premises hold. Where a caller takes the
   model's join for them: the model's join is the text of the
   compiler's N-WAY join. The compiler's default is the BINARY join,
   of which the model has no text; it makes the n-way join where the
   flag for the join algorithm says n-way, and beside the binary join
   where it says checked.

   WHAT IT DOES NOT SAY: that a join has the contract, or the things
   of [answer_in_range_at_uses]; anything of the compiler's join;
   anything of a handler that is recursive.

   A CLOSED WITNESS THAT THE PREMISES CAN HOLD TOGETHER WHERE THE
   TARGET KNOWS A VARIABLE OF THE USE is in
   FlambdaModelJoinInRangeUseWitnessSpec.v: every premise of the
   second statement holds of the term, the application and the
   property of the witness of FlambdaModelJoinInRangeWitnessSpec.v
   and of the inputs of a join whose one use knows one variable that
   the source does not know, WITH A TARGET AND AN ANALYSIS THAT ARE
   CHOSEN (the target is the use; the analysis is the empty one);
   [answer_in_range] is false of them. NO FUNCTION THAT COMPUTES A
   JOIN IS CALLED THERE, AND THE MODEL'S OWN JOIN DOES NOT ANSWER
   THAT TARGET ON THOSE INPUTS (computed): the head of that file
   says what the witness is not. (The witness of
   FlambdaModelJoinInRangeWitnessSpec.v, whose target learns nothing,
   has the premises of this rule too, by the first statement.)

   NOTHING WAS COUNTED OF THIS STATEMENT. It is about the model alone
   and names no join; its premises on the join (the contract,
   [answer_in_range_at_uses]) are shown of no join of the compiler,
   and of no closed join of the model that learns something. WHAT
   WAS COUNTED AT THE COMPILER'S N-WAY JOIN, outside this tree, is of
   three things of the compiler that are LIKE three of the things
   asked of each use. THEY ARE NOT THESE PREMISES, AND THE COUNTS
   ARE NO BOUNDS ON WHERE THE PREMISES HOLD: the second thing counted
   can fail where the premise holds (the variable may have a
   definition in the analysis, which was not counted), and the third
   was not decided at some uses. (The notes of version 17b of the
   table of reach, 28 November 2026: runs of the compiler's Simplify
   on 1021 units of the tree's tests UNDER THE FLAG OF THE N-WAY
   JOIN, which is not the compiler's default; no input built by
   hand.) The joins of the
   uses of a continuation are 2516 at the default level and 3133 at
   -O3; their uses that are not bottom are 2516 (one at each join)
   and 3720.
   - "The use knows every variable that the source knows": at every
     one of those uses.
   - "Every variable that the join brings into its result under its
     own name is known to the use": at 2516 of 2516 and at 3673 of
     3720. IT FAILS at 47 uses, of 41 joins, all at -O3: there the
     second thing asked here fails unless the analysis has a
     definition for the variable, which was not counted.
   - "Every variable that the join makes has a simple at the use":
     at 2516 of 2516 and at 3714 of 3720; not decided at 6 uses, of
     2 joins.
   - All three at every use that is not bottom: at 2516 of 2516
     joins and at 3091 of 3133.
   NOT COUNTED: that a constant of a definition is in range; that
   the target knows no other variable (one that a meet of the last
   phase of the join defines: whether that can be is not known
   here); the contract; anything of the binary join, of which the
   model has no text.

   Nothing is assumed.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec FlambdaJoinEnv
  FlambdaJoinSpec FlambdaJoinInTermsSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelJoinOnRunsSpec FlambdaModelJoinExitsSpec
  FlambdaModelJoinTargetRangeSpec FlambdaModelJoinInRangeSpec.
Import ListNotations.

(* ======================================================================== *)
(* The definition                                                           *)
(* ======================================================================== *)

(* WHAT IS SUPPOSED OF THE ANSWER OF A JOIN FOR THE RANGE OF THE
   TARGET, beside its contract, AT THE USES THAT ARE NOT BOTTOM: the
   analysis describes the uses; and each use that is not bottom
   knows every variable that the source knows; every variable that
   the target knows is known to the source, or to that use, or has a
   definition in the analysis; every variable with a definition that
   the source does not know has a simple at that use
   ([kept_defined_at]); and a constant of a definition there is in
   range. *)
Definition answer_in_range_at_uses {A : Type} (inputs : join_inputs A)
    (target : Typing_env.t) (analysis : Analysis.t A) : Prop :=
  analysis_describes_uses inputs target analysis
  ∧ ∀ (index : Index.t) (use : Typing_env.t),
      use_at inputs index use ->
      Typing_env.is_bottom use = false ->
      (∀ x : variable, knows (source inputs) x -> knows use x)
      ∧ (∀ x : variable,
           knows target x ->
           knows (source inputs) x
           ∨ knows use x
           ∨ is_bound x (Analysis.definitions_in_joined_envs analysis)
             = true)
      ∧ kept_defined_at inputs analysis index
      ∧ constants_of_definitions_in_range
          (Analysis.definitions_in_joined_envs analysis) index.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* What the rule of FlambdaModelJoinInRangeSpec.v supposes of the
   answer gives what this one supposes. *)
Definition in_range_gives_at_uses_statement : Prop :=
  ∀ (A : Type) (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A),
    answer_in_range inputs target analysis ->
    answer_in_range_at_uses inputs target analysis.

(* The rule, with the premise that asks less. *)
Definition joined_in_range_use_admit_statement : Prop :=
  ∀ (good good_use extra : Typing_env.t -> static_env -> env -> Prop)
    (A : Type) (avoid : list variable) (tenv : Typing_env.t)
    (k : continuation) (params : list variable)
    (metadata : handler_metadata) (body : expr)
    (applications : list (Typing_env.t * list simple))
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A),
    (∀ (use : Typing_env.t) (statics : static_env) (valuation : env),
       good_use use statics valuation ->
       statics_valid statics ∧ known_in_range use statics valuation) ->
    (∀ vars : env,
       exits_shown (within good tenv vars) tenv body k metadata
         applications) ->
    source_shown tenv params metadata (source inputs) ->
    source_known params applications (source inputs) ->
    uses_shown good good_use params metadata applications inputs ->
    join_guarantees_on
      (fun (_ : Index.t) (use : Typing_env.t) => run_with_values use)
      typing_env_invariant avoid inputs target analysis ->
    answer_in_range_at_uses inputs target analysis ->
    target_good good good_use extra params applications inputs target
      analysis ->
    exits_admit good (valid_in_range_with extra) tenv body k params metadata
      target.
