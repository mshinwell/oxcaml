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
   every variable that the target of a join knows. That is not said of
   every valuation that satisfies the target: the premises are about a
   valuation of one use and a second valuation, which the reader gives.

   THIS FILE NAMES THE MODEL ONLY, and no file of Simplify in Rocq. Its
   place is in the model, beside types/join/FlambdaJoinInTermsSpec.v:
   it is to move there.

   This file is to be reviewed: the two definitions and the statement.
   The proof is in FlambdaModelJoinTargetRangeProofs.v, which needs no
   review.

   What it is for. The contract of a join (FlambdaJoinSpec.v,
   [join_admits_use]) says of the valuation of the target that it
   satisfies the target, that it gives the variables that the use and
   the source know what the valuation of the use gives them, and that
   the definitions of the analysis hold in it. It does not say that
   this valuation gives a value to every variable that the target
   knows, nor that the values are in range (FlambdaRangeSpec.v). The
   next join asks the first of its use, and the rules for exits of
   this folder ask both of the valuation of an environment (the
   second part of [known_in_range], FlambdaModelExitsSpec.v).

   What is stated ([target_valued_in_range_statement]). No join is
   named. The premises are about one use, its valuation and a second
   valuation. If
   - the use knows every variable that the source knows;
   - every variable that the target knows is known to the source or
     has a definition in the analysis;
   - the analysis speaks of the uses as the contract says
     ([analysis_describes_uses], FlambdaJoinSpec.v);
   - every definition of a variable that the source does not know has
     a [Simple] at this use ([kept_defined_at],
     FlambdaJoinInTermsSpec.v);
   - a constant that a definition has at this use is in range
     ([constants_of_definitions_in_range]);
   - the valuation of the use gives a value in range to every
     variable that the use knows ([valued_in_range]);
   - the second valuation gives the variables that the source knows
     what the first gives them, and the definitions hold in it
     ([agrees_on_known], [definitions_hold], FlambdaJoinSpec.v);
   then the second valuation gives a value in range to every variable
   that the target knows.

   Where the premises come from.
   - The second is not true of every join. It fails where the target
     knows a variable that the source does not know and that has no
     definition in the analysis. IT FAILS OF THE MODEL'S OWN JOIN ON
     INSTANCES, computed and not proved, in no file of this folder:
     the join brings into the target, under its own name, a variable
     that the uses know and that the source does not know, and the
     analysis has no definition for it. On some of the instances
     every use knows the variable; on others one use of two does.
     Whether a meet of the last phase of a join can define such a
     variable too is not known here. HERE THE SECOND IS A PREMISE,
     owed by who uses the theorem. Two closed instances.
     [joined_in_range_witnessed_statement]
     (FlambdaModelJoinInRangeWitnessSpec.v) has it with nothing to
     show: its target knows no variable. At
     [use_witness_not_in_range_statement]
     (FlambdaModelJoinInRangeUseWitnessSpec.v) it FAILS: the target is
     CHOSEN, and the contract of a join is proved of it; no join is
     computed there.
   - The third is a part of [join_guarantees]. The fourth is what the
     test [kept_defined_at_uses_b] gives at a use that is not bottom.
     The two clauses of the last premise ([agrees_on_known] and
     [definitions_hold]) are in the conclusion of [join_admits_use].
   - The sixth is not given by [join_admits_use]: it is owed at the
     use, as the first is.
   - The fifth is owed by who uses the theorem: that a constant of a
     definition of the analysis is in range. The first of the two
     closed instances above has it with nothing to show: its
     analysis has no definition.

   What this does not give.
   - Nothing about the static environment. That it is in range
     ([statics_in_range], FlambdaRangeSpec.v: the numbers of every
     code that is bound, and what every symbol is bound to) is the
     same before and after: the join does not change the static
     environment.
   - Nothing about the names under a relation of the tag. A
     [Get_tag] relation is true of an immediate with any number
     (FlambdaTypeMeaningSpec.v), so that no such name holds an
     immediate does not follow from what the contract gives.
   - Nothing about a variable that the valuation gives a value to and
     that the target does not know.

   Nothing is assumed beyond the premises of the statement.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaPrimitiveSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaJoinEnv FlambdaJoinSpec FlambdaJoinInTermsSpec.
Import ListNotations.

(* A valuation gives a value in range to every variable that an
   environment knows. *)
Definition valued_in_range (tenv : Typing_env.t) (valuation : env) : Prop :=
  ∀ x : variable,
    knows tenv x ->
    ∃ v : value, lookup x valuation = Some v ∧ value_in_range v = true.

(* A constant that a definition has at the use of index [index] is in
   range. *)
Definition constants_of_definitions_in_range
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind))
    (index : Index.t) : Prop :=
  ∀ (x : variable) (simples : Simples_in_joined_envs.t) (kind : flambda_kind)
    (c : const),
    lookup x definitions = Some (simples, kind) ->
    Simples_in_joined_envs.find index simples = Some (Const c) ->
    const_in_range c = true.

(* The second valuation gives a value in range to every variable that
   the target knows. *)
Definition target_valued_in_range_statement : Prop :=
  ∀ (A : Type) (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) (index : Index.t) (use : Typing_env.t)
    (valuation valuation' : env),
    use_at inputs index use ->
    (∀ x : variable, knows (source inputs) x -> knows use x) ->
    (∀ x : variable,
       knows target x ->
       knows (source inputs) x
       ∨ is_bound x (Analysis.definitions_in_joined_envs analysis) = true) ->
    analysis_describes_uses inputs target analysis ->
    kept_defined_at inputs analysis index ->
    constants_of_definitions_in_range
      (Analysis.definitions_in_joined_envs analysis) index ->
    valued_in_range use valuation ->
    agrees_on_known (source inputs) valuation valuation' ->
    definitions_hold (Analysis.definitions_in_joined_envs analysis) index
      valuation valuation' ->
    valued_in_range target valuation'.
