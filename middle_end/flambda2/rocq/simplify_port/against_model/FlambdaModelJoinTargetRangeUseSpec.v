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

(* Under the premises below, a valuation gives a value in range to
   every variable that the target of a join knows. The target may
   know a variable that this use knows and the source does not.

   THIS FILE NAMES THE MODEL ONLY, and no file of Simplify in Rocq. Its
   place is in the model, beside types/join/FlambdaJoinInTermsSpec.v:
   it is to move there with FlambdaModelJoinTargetRangeSpec.v.

   This file is to be reviewed: the statement. The proof is in
   FlambdaModelJoinTargetRangeUseProofs.v, which needs no review. The
   two definitions that the statement names ([valued_in_range],
   [constants_of_definitions_in_range]) are those of
   FlambdaModelJoinTargetRangeSpec.v.

   What it is for. [target_valued_in_range_statement]
   (FlambdaModelJoinTargetRangeSpec.v) has the premise that every
   variable that the target knows is known to the source or has a
   definition in the analysis. That premise fails of a join that
   brings a variable in: a variable that uses know and the source
   does not, which the target then knows under its own name, with no
   definition in the analysis. (The model's own join does so on
   instances, computed and not proved, in no file of this folder.)
   This file states the same conclusion with that premise made
   weaker: the variable may also be one that THIS USE knows. One
   other premise asks more ("What differs", below), and neither
   statement is shown from the other.

   What is stated ([target_valued_in_range_at_use_statement]). No
   join is named. The premises are about one use, its valuation and a
   second valuation. If
   - the use knows every variable that the source knows;
   - every variable that the target knows is known to the source, or
     to this use, or has a definition in the analysis;
   - the analysis speaks of the uses as the contract says
     ([analysis_describes_uses], FlambdaJoinSpec.v);
   - every definition of a variable that the source does not know has
     a [Simple] at this use ([kept_defined_at],
     FlambdaJoinInTermsSpec.v);
   - a constant that a definition has at this use is in range
     ([constants_of_definitions_in_range]);
   - the valuation of the use gives a value in range to every
     variable that the use knows ([valued_in_range]);
   - the second valuation gives the variables that the use knows what
     the first gives them, and the definitions hold in it
     ([agrees_on_known], [definitions_hold], FlambdaJoinSpec.v);
   then the second valuation gives a value in range to every variable
   that the target knows.

   What differs from [target_valued_in_range_statement]. The second
   premise has one case more ("or to this use"). The last premise
   asks the agreement on what the USE knows, in the place of the
   agreement on what the source knows: the first premise makes it the
   stronger of the two. The conclusion of [join_admits_use]
   (FlambdaJoinSpec.v) has both agreements.

   Where the premises come from.
   - The second is owed by who uses the theorem. A closed instance
     has it at every use that is not bottom, of a target that is
     CHOSEN and knows a variable brought in, no join being computed
     ([in_range_use_witnessed_statement],
     FlambdaModelJoinInRangeUseWitnessSpec.v). It says of this
     use that it knows every variable that the target knows, that
     the source does not know and that the analysis has no
     definition for. So it FAILS at a use that does not know one of
     the variables that the join brings in. On instances of the
     model's own join (computed and not proved, in no file of this
     folder) one use of two knows such a variable: there it fails at
     the other use. How many uses of the joins of a compilation know
     every such variable is not counted.
   - The others are as in FlambdaModelJoinTargetRangeSpec.v: the
     third is a part of [join_guarantees]; the fourth is what the
     test [kept_defined_at_uses_b] gives at a use that is not bottom;
     the two clauses of the last are in the conclusion of
     [join_admits_use]; the first and the sixth are owed at the use;
     the fifth is owed by who uses the theorem (the closed instance
     above has it with nothing to show: its analysis has no
     definition).

   What this does not give: what FlambdaModelJoinTargetRangeSpec.v
   does not give (nothing about the static environment, nothing
   about the names under a relation of the tag, nothing about a
   variable that the target does not know).

   Nothing is assumed beyond the premises of the statement.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaPrimitiveSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaJoinEnv FlambdaJoinSpec FlambdaJoinInTermsSpec.
From SimplifyPortAgainstModel Require Import
  FlambdaModelJoinTargetRangeSpec.
Import ListNotations.

(* The second valuation gives a value in range to every variable that
   the target knows. *)
Definition target_valued_in_range_at_use_statement : Prop :=
  ∀ (A : Type) (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) (index : Index.t) (use : Typing_env.t)
    (valuation valuation' : env),
    use_at inputs index use ->
    (∀ x : variable, knows (source inputs) x -> knows use x) ->
    (∀ x : variable,
       knows target x ->
       knows (source inputs) x
       ∨ knows use x
       ∨ is_bound x (Analysis.definitions_in_joined_envs analysis) = true) ->
    analysis_describes_uses inputs target analysis ->
    kept_defined_at inputs analysis index ->
    constants_of_definitions_in_range
      (Analysis.definitions_in_joined_envs analysis) index ->
    valued_in_range use valuation ->
    agrees_on_known use valuation valuation' ->
    definitions_hold (Analysis.definitions_in_joined_envs analysis) index
      valuation valuation' ->
    valued_in_range target valuation'.
