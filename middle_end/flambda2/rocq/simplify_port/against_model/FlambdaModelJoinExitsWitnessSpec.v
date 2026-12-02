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


(* A WITNESS OF THE HYPOTHESES OF A PREMISE, AND NO RULE: of the
   first use of one join, computed by the model's functions, and of
   valuations that are written out, all that the premise
   [target_good] of the rule of a join at the exits of a body
   ([joined_exits_admit_statement], FlambdaModelJoinExitsSpec.v)
   supposes of the valuations holds together. NO TERM IS RUN, in the
   model or in the compiler: the valuations are chosen, and the
   hypotheses are shown of them. IT IS NOT A WITNESS OF
   [target_good] ITSELF, which is of every use and all valuations:
   and with the tags as the property that it concludes, it is false
   of these valuations.

   THIS FILE NAMES THE MODEL ONLY, and three files beside it:
   FlambdaModelJoinExitsSpec.v, for [target_good] and
   [agrees_at_use]; FlambdaModelExitsSpec.v, for [known_in_range];
   and FlambdaModelTagsJoinInstanceSpec.v (of the owner of
   types/join, with FlambdaModelTagsSpec.v), for the join and the two
   valuations.

   This file is to be reviewed: the three definitions and the two
   statements. The proofs are in FlambdaModelJoinExitsWitnessProofs.v,
   which needs no review.

   WHY. [target_good] is a premise of the form "for every use and
   valuations of which twelve things hold, the valuation of the
   target has a property". A premise of that form is of use only if
   the twelve things can hold together. [target_good_run] is the
   twelve (ITS NAME SAYS "run", the word of
   FlambdaModelJoinOnRunsSpec.v for the index of a use with a
   valuation of it: it is no run of a term), and the first statement
   says that [target_good] is that premise, word for word. The
   second statement gives a use and valuations of which they hold.

   THE USE AND THE VALUATIONS. The join is the one of
   FlambdaModelTagsJoinInstanceSpec.v: three uses of a parameter (an
   immediate 0 or 1; a block of tag 0; a block of tag 1), joined by
   the model's join with the model's meet and the compiler's
   choices. The use is the first, and its valuation is the valuation
   of the first use of that file, in which the parameter holds the
   immediate 0; the valuation of the target is the one of that file.
   The application is taken to be the first use itself, with no
   argument, and the handler to have no parameter: SO NOTHING IS
   BOUND, AND THE VALUATION OF THE USE IS THAT OF THE APPLICATION.
   The static environment is the empty one. The property of the two
   valuations of the use is [valid_tags_in_range]: the static
   environment is valid; no name under a [Get_tag] relation holds an
   immediate; THE WHOLE STATIC ENVIRONMENT IS IN RANGE, the numbers
   of the code that it binds and what each symbol is bound to
   ([statics_in_range]: of the empty one, nothing is asked); and
   every variable that the environment knows has a value in range
   (what the theorems about Simplify ask of the valuation of a use).

   WHAT THE SECOND STATEMENT SAYS OF THEM.
   - The twelve things hold ([target_good_run]).
   - The valuation of the use satisfies the source too.
   - The valuation of the target has [valid_in_range] at the target:
     the static environment is valid; the whole static environment is
     in range; and every variable that the target knows has a value
     in range.
   - IT HAS NOT THE TAGS at the target (the statement of
     FlambdaModelTagsJoinInstanceSpec.v, said again): so, of these
     valuations, a premise [target_good] that concluded the tags
     would be false.

   WHAT THIS DOES NOT WITNESS.
   - THE SIX OTHER PREMISES of [joined_exits_admit_statement] together
     with this one: that the exits of a body are shown of
     applications, that the source and the uses are shown of them,
     that the source mentions only what they know, that the join has
     the contract for the valuations of the uses that have a
     property ([join_guarantees_on]), and that those of the
     applications have it ([good_runs]). No body is here.
   - THAT THE CONTRACT [join_guarantees_on] HOLDS OF THIS JOIN. It is
     proved of no closed join that learns something: what is proved
     of the transcribed join supposes a test on the answer
     ([kept_defined_at_uses_b]), and this join does not pass it (the
     variable of the tag has no definition at the first use).
   - A handler with a parameter that is bound, or an application
     that knows less than its use.
   - Anything of the compiler's join: the join is the model's, which
     is the text of the compiler's N-WAY join. The compiler's default
     is the BINARY join, of which the model has no text; it makes the
     n-way join where the flag for the join algorithm says n-way, and
     beside the binary join where it says checked.

   Nothing is assumed.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaJoinEnv FlambdaJoinSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelTagsSpec
  FlambdaModelExitsSpec FlambdaModelJoinExitsSpec
  FlambdaModelTagsJoinInstanceSpec.
Import ListNotations.

(* ======================================================================== *)
(* What [target_good] supposes of a use and of valuations                   *)
(* ======================================================================== *)

(* The twelve hypotheses of [target_good]
   (FlambdaModelJoinExitsSpec.v), in their order, of: an
   application at an index, the use of the join at that index, a
   valuation that is good at the application, the valuation with the
   parameters bound, a valuation of the use that agrees with it,
   satisfies the use and has [good_use], and a valuation of the
   target that has what the contract of a join gives. *)
Definition target_good_run {A : Type}
    (good good_use : Typing_env.t -> static_env -> env -> Prop)
    (params : list variable)
    (applications : list (Typing_env.t * list simple))
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) (index : Index.t)
    (application : Typing_env.t * list simple) (use : Typing_env.t)
    (statics : static_env)
    (valuation valuation' valuation_use valuation'' : env) (vs : list value)
    : Prop :=
  nth_error applications index = Some application
  ∧ use_at inputs index use
  ∧ good (fst application) statics valuation
  ∧ bind_params params vs valuation = Some valuation'
  ∧ agrees_at_use (fst application) params valuation' valuation_use
  ∧ typing_env_satisfied_strictly statics valuation_use use
  ∧ good_use use statics valuation_use
  ∧ typing_env_satisfied_strictly statics valuation'' target
  ∧ agrees_on_known use valuation_use valuation''
  ∧ agrees_on_known (source inputs) valuation_use valuation''
  ∧ definitions_hold (Analysis.definitions_in_joined_envs analysis) index
      valuation_use valuation''
  ∧ definitions_hold (Analysis.canonical_definitions_at_normal_mode analysis)
      index valuation_use valuation''.

(* [target_good] is the premise that, of all of which the twelve
   hold, the valuation of the target has [good_h]. *)
Definition target_good_run_parts_statement : Prop :=
  ∀ (A : Type)
    (good good_use good_h : Typing_env.t -> static_env -> env -> Prop)
    (params : list variable)
    (applications : list (Typing_env.t * list simple))
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A),
    target_good good good_use good_h params applications inputs target
      analysis
    <-> ∀ (index : Index.t) (application : Typing_env.t * list simple)
          (use : Typing_env.t) (statics : static_env)
          (valuation valuation' valuation_use valuation'' : env)
          (vs : list value),
          target_good_run good good_use params applications inputs target
            analysis index application use statics valuation valuation'
            valuation_use valuation'' vs ->
          good_h target statics valuation''.

(* ======================================================================== *)
(* The two properties                                                       *)
(* ======================================================================== *)

(* What is asked of the valuation of a use: the static environment is
   valid; no name under a [Get_tag] relation of the environment holds
   an immediate; THE WHOLE STATIC ENVIRONMENT IS IN RANGE, the numbers
   of the code that it binds and what each symbol is bound to
   ([statics_in_range], in [known_in_range]); and every variable that
   the environment knows has a value in range. *)
Definition valid_tags_in_range : Typing_env.t -> static_env -> env -> Prop :=
  fun (tenv : Typing_env.t) (statics : static_env) (valuation : env) =>
    statics_valid statics
    ∧ tags_of_blocks valuation tenv
    ∧ known_in_range tenv statics valuation.

(* The same without the tags. *)
Definition valid_in_range : Typing_env.t -> static_env -> env -> Prop :=
  fun (tenv : Typing_env.t) (statics : static_env) (valuation : env) =>
    statics_valid statics ∧ known_in_range tenv statics valuation.

(* ======================================================================== *)
(* The use and the valuations                                               *)
(* ======================================================================== *)

(* Of the first use of the join of FlambdaModelTagsJoinInstanceSpec.v
   and the valuation of the first use of that file, with the
   application taken to
   be that use with no argument, no parameter, and the empty static
   environment: the twelve things hold, with [valid_tags_in_range] as
   the property at the application and at the use; the valuation of
   the use satisfies the source; the valuation of the target has
   [valid_in_range] at the target; and it has not the tags there. *)
Definition target_good_run_witnessed_statement : Prop :=
  ∃ (use target : Typing_env.t) (analysis : Analysis.t unit),
    tags_instance_joined = Some (target, analysis)
    ∧ target_good_run valid_tags_in_range valid_tags_in_range []
        [(use, [])] tags_instance_inputs target analysis 0%nat (use, []) use
        empty_static_env tags_instance_valuation_of_use
        tags_instance_valuation_of_use tags_instance_valuation_of_use
        tags_instance_valuation_of_target []
    ∧ typing_env_satisfied_strictly empty_static_env
        tags_instance_valuation_of_use (source tags_instance_inputs)
    ∧ valid_in_range target empty_static_env
        tags_instance_valuation_of_target
    ∧ ~ tags_of_blocks tags_instance_valuation_of_target target.
