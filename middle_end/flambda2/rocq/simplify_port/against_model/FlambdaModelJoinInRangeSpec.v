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

(* THE EXITS OF A BODY AT A JOIN, FOR VALUATIONS IN RANGE: one
   statement about the model alone. It puts together the rule of a
   join at the exits of a body ([joined_exits_admit_statement],
   FlambdaModelJoinExitsSpec.v), the statement that the valuations in
   range have the property of the runs
   ([good_runs_in_range_statement], the same file) and the statement
   that the valuation of the target is in range
   ([target_valued_in_range_statement],
   FlambdaModelJoinTargetRangeSpec.v), so that a caller has ONE rule
   with the premises that are left.

   THIS FILE NAMES THE MODEL ONLY, and the files of this folder that
   it imports: FlambdaModelJoinExitsSpec.v, FlambdaModelExitsSpec.v
   (for [known_in_range]), FlambdaModelJoinOnRunsSpec.v (for the
   contract of a join on runs, [join_guarantees_on]) and
   FlambdaModelJoinTargetRangeSpec.v.

   This file is to be reviewed: the two definitions and the
   statement. The proof is in FlambdaModelJoinInRangeProofs.v, which
   needs no review.

   WHAT IT SAYS ([exits_admit], FlambdaModelExitsSpec.v). OF THE
   EXITS THAT [exits_admit] SPEAKS OF, AND OF NO OTHER: a run of the
   body from a start that has the property, with closed static code
   and a start in range, that leaves by [k] with values of the kinds
   and subkinds of the handler, to which the parameters are bound.
   Of each such exit there is a valuation with which a run starts
   under the target of a join, and that has [valid_in_range_with
   extra] at the target: the static environment is valid; the WHOLE
   static environment is in range, and every variable that the
   target knows has a value in range ([known_in_range]); and [extra]
   holds.

   UNDER ALL THE PREMISES. Those of the rule of a join that the
   statement does not discharge:
   - the exits of the body by [k] are shown of the applications, each
     with a valuation that also satisfies the environment of the
     [Let_cont] ([within]);
   - the source and the uses are shown of them ([source_shown],
     [source_known], [uses_shown]), where the property [good_use] of
     the valuation of a use gives that the static environment is
     valid and that the valuation is in range where the use knows;
   - THE JOIN HAS THE CONTRACT ON THE RUNS WITH VALUES
     ([join_guarantees_on] at [run_with_values], with the invariant
     of an environment as what is well formed). IT IS A PREMISE. It
     is proved of no closed join that learns something: what is
     proved of the model's join supposes a test on its answer. (WHICH
     JOIN: the model's join is the text of the compiler's N-WAY
     join. The compiler's default is the BINARY join, of which the
     model has no text; it makes the n-way join where the flag for
     the join algorithm says n-way, and beside the binary join where
     it says checked.)
   AND THOSE OF THE RANGE OF THE TARGET ([answer_in_range]), which no
   file of this folder shows of a join that learns something:
   - each use knows every variable that the source knows;
   - every variable that the target knows is known to the source or
     has a definition in the analysis (IT FAILS WHERE THE TARGET
     KNOWS A VARIABLE THAT THE SOURCE DOES NOT KNOW AND THAT HAS NO
     DEFINITION IN THE ANALYSIS. IT FAILS OF THE MODEL'S OWN JOIN ON
     INSTANCES, computed and not proved, in no file of this folder:
     THE JOIN BRINGS INTO THE TARGET, UNDER ITS OWN NAME, A VARIABLE
     THAT THE USES KNOW and that the source does not know, and the
     analysis has no definition for it (types/join/FlambdaJoinEnv.v,
     the imported variables). Tested outside this tree (28 November
     2026), on inputs built by hand: where both of two uses know the
     variable, the target knows it and the analysis has no definition
     for it on 6 of 6 inputs; where one of the two uses knows it, on
     4 of 12 inputs, and on the other 8 the target does not know it.
     THE COMPILER'S N-WAY JOIN BRINGS VARIABLES IN ON UNITS OF THE
     TREE'S TESTS. A count outside this tree (version 16 of the table
     of reach, 27 November 2026: runs of the compiler's Simplify on
     those units UNDER THE FLAG OF THE N-WAY JOIN, which is not the
     compiler's default; no input built by hand): the compiler's join
     of the uses of a continuation defines in its result a variable
     of the environments joined at 502 of 2516 joins at the default
     flags and at 724 of 3133 at -O3; at 41 of the 3133, and at none
     of the 2516, it brings in a variable, with an equation, that
     some and not all of the environments joined know. IT IS A COUNT
     OF WHAT THE COMPILER'S JOIN DEFINES, NOT OF WHETHER THE ANALYSIS
     HAS A DEFINITION: that was not counted; and nothing was counted
     of the binary join, the compiler's default, of which the model
     has no text. WHETHER A MEET OF THE LAST PHASE OF A JOIN CAN
     DEFINE SUCH A VARIABLE TOO IS NOT KNOWN HERE. A CLOSED INSTANCE
     AT WHICH IT FAILS is in FlambdaModelJoinInRangeUseWitnessSpec.v:
     its target is CHOSEN, and the contract of a join is proved of
     it; NO JOIN IS COMPUTED THERE. This file builds no join at which
     it fails);
   - the analysis describes the uses; at each use, every variable
     with a definition that the source does not know has a simple
     there, and a constant of a definition there is in range.
   AND, FOR [extra]: what the contract gives of the valuation of the
   target gives [extra] of it ([target_good] at [extra]). For the
   property that every valuation has, this premise is discharged by
   a theorem ([target_good_always_statement]); it stays a premise of
   the statement. FOR THE TAGS IT IS A PREMISE
   THAT NO FILE OF THIS FOLDER SHOWS, and that is false of one join
   that the model computes (FlambdaModelJoinExitsWitnessSpec.v).

   WHAT IT DOES NOT SAY: that a join has the contract, or the five
   things of [answer_in_range]; anything of the compiler's join;
   anything of a handler that is recursive.

   A CLOSED WITNESS THAT THE PREMISES CAN HOLD TOGETHER IS IN
   FlambdaModelJoinInRangeWitnessSpec.v: every premise of the
   statement holds of one term, one application and the inputs of a
   join on the environment that knows nothing, WITH A TARGET AND AN
   ANALYSIS THAT ARE CHOSEN (the target is the source; the analysis
   is the empty one): the contract of a join is proved of them
   directly, and NO FUNCTION THAT COMPUTES A JOIN IS CALLED. A run
   of the term leaves by the continuation. THAT TARGET LEARNS
   NOTHING. No witness with a join that learns something is
   provided: the contract of the join is proved of no closed join
   that learns something. (The twelve things that [target_good]
   supposes hold together of one use of a join that does learn, and
   of valuations that are written out:
   FlambdaModelJoinExitsWitnessSpec.v; no term is run there.)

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
  FlambdaModelJoinTargetRangeSpec.
Import ListNotations.

(* ======================================================================== *)
(* The two definitions                                                      *)
(* ======================================================================== *)

(* The property of the valuation of the target: the static
   environment is valid; the whole static environment is in range,
   and every variable that the environment knows has a value in
   range; and [extra] holds. *)
Definition valid_in_range_with
    (extra : Typing_env.t -> static_env -> env -> Prop)
    : Typing_env.t -> static_env -> env -> Prop :=
  fun (tenv : Typing_env.t) (statics : static_env) (valuation : env) =>
    statics_valid statics
    ∧ known_in_range tenv statics valuation
    ∧ extra tenv statics valuation.

(* WHAT IS SUPPOSED OF THE ANSWER OF A JOIN FOR THE RANGE OF THE
   TARGET, beside its contract: each use knows every variable that
   the source knows; every variable that the target knows is known
   to the source or has a definition in the analysis; the analysis
   describes the uses; and, at each use, every variable with a
   definition that the source does not know has a simple there
   ([kept_defined_at]), and a constant of a definition there is in
   range. *)
Definition answer_in_range {A : Type} (inputs : join_inputs A)
    (target : Typing_env.t) (analysis : Analysis.t A) : Prop :=
  (∀ (index : Index.t) (use : Typing_env.t),
     use_at inputs index use ->
     ∀ x : variable, knows (source inputs) x -> knows use x)
  ∧ (∀ x : variable,
       knows target x ->
       knows (source inputs) x
       ∨ is_bound x (Analysis.definitions_in_joined_envs analysis) = true)
  ∧ analysis_describes_uses inputs target analysis
  ∧ ∀ (index : Index.t) (use : Typing_env.t),
      use_at inputs index use ->
      kept_defined_at inputs analysis index
      ∧ constants_of_definitions_in_range
          (Analysis.definitions_in_joined_envs analysis) index.

(* ======================================================================== *)
(* The statement                                                            *)
(* ======================================================================== *)

Definition joined_in_range_exits_admit_statement : Prop :=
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
    answer_in_range inputs target analysis ->
    target_good good good_use extra params applications inputs target
      analysis ->
    exits_admit good (valid_in_range_with extra) tenv body k params metadata
      target.
