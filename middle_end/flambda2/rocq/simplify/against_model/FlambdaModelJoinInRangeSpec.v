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

(* The statement here, about the model alone, is about the exits of a body
   at a join, for valuations in range. It puts together
   [joined_exits_admit_statement], the rule of a join at the exits of a body,
   and [good_runs_in_range_statement], both of FlambdaModelJoinExitsSpec.v,
   and [target_valued_in_range_statement] (FlambdaModelJoinTargetRangeSpec.v).
   The proof is in FlambdaModelJoinInRangeProofs.v. README.md explains the
   terms model, starts and in range, and which join and meet are meant.

   [inputs] are the source, the scope after which the uses are cut, and the
   uses of a join; [target] and [analysis] are a proposed answer. The
   conclusion is [exits_admit] (FlambdaModelExitsSpec.v): at each exit of
   [body] by [k] from a [good] start in range with closed static code, with
   values of the kinds and subkinds of the handler bound to its parameters,
   a run starts under [target] with a valuation that has
   [valid_in_range_with extra].

   The rule requires a listed application for each such exit, with a start
   where its arguments have the exit values and the valuation satisfies the
   [Let_cont] environment [tenv] ([exits_shown] at [within]). It assumes
   that the source holds where the handler is entered with its parameters
   bound ([source_shown]), [source_known] and [uses_shown], and that
   [good_use] gives a valid static environment and [known_in_range]. It also
   assumes [join_guarantees_on] at [run_with_values], [answer_in_range], and
   [target_good] at [extra]; where [extra] is [good_always], the last follows
   from [target_good_always_statement]. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec FlambdaJoinEnv
  FlambdaJoinSpec FlambdaJoinInTermsSpec.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelJoinOnRunsSpec FlambdaModelJoinExitsSpec
  FlambdaModelJoinTargetRangeSpec.
Import ListNotations.

(* ======================================================================== *)
(* The two definitions                                                      *)
(* ======================================================================== *)

(* The static environment is valid, [known_in_range] holds (the whole static
   environment is in range, and every variable that [tenv] binds has a value
   in range), and [extra] holds. *)
Definition valid_in_range_with
    (extra : Typing_env.t -> static_env -> env -> Prop)
    : Typing_env.t -> static_env -> env -> Prop :=
  fun (tenv : Typing_env.t) (statics : static_env) (valuation : env) =>
    statics_valid statics
    ∧ known_in_range tenv statics valuation
    ∧ extra tenv statics valuation.

(* The rule assumes this of the answer of a join for the range of the
   target, beside its contract. An environment knows a variable when it binds
   it at any name mode ([knows], FlambdaJoinSpec.v). *)
Definition answer_in_range {A : Type} (inputs : join_inputs A)
    (target : Typing_env.t) (analysis : Analysis.t A) : Prop :=
  (∀ (index : Index.t) (use : Typing_env.t),
     use_at inputs index use ->
     ∀ x : variable, knows (source inputs) x -> knows use x)
  (* CR-someday mshinwell: This conjunct leaves out a join whose target knows
     a variable that the source does not know and that has no definition in
     the analysis. The model's join can bring into its target such a variable
     that the uses know (the imported variables of
     types/join/FlambdaJoinEnv.v). FlambdaModelJoinInRangeUseWitnessSpec.v
     has a target with the contract of a join at which the conjunct fails
     ([use_witness_not_in_range_statement]). *)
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
