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

(* THE EXITS OF TWO ALPHA-EQUIVALENT TERMS, WITH THEIR STATIC ENVIRONMENTS.

   This file is to be reviewed: [statics_code_match], [world_match] and the
   statement.

   alpha_equivalent_sound (FlambdaAlphaProofs.v) gives alpha-equivalent terms
   the same BEHAVIOURS, which carry no static environment. An exit world
   (FlambdaExitWorldSpec.v) carries the static environment of the state
   that takes the last step, and that NEED NOT be the same for two
   alpha-equivalent terms: [Alpha_code] renames the binders of closed code
   of a [Let_static], and that code is in the static environment of every
   later exit. Here: from one start, an exit of one term gives an exit of
   the other with the same continuation, values, heap and read record, the
   same statically allocated values, and code that is paired id for id,
   entry for entry, and the same up to its bound names by the model's
   comparison ([code_eqb], FlambdaCompareSpec.v)
   ([exits_world_match_statement]).

   WEAKER THAN THE STATEMENT FIRST WRITTEN, which paired the code by
   alpha-equivalence (code for code, as the code of a [Let_static]). The
   comparison accepts more: a handler or code that repeats a parameter
   against one that does not, and code with a free name renamed outside it
   (expr_eqb_repeated_parameter_statement and expr_eqb_open_code_statement,
   FlambdaCompareAlphaSpec.v), which alpha-equivalence does not; the model
   has the converse only for closed code with locally distinct binders
   (expr_eqb_alpha_equivalent_statement,
   FlambdaCompareConverseSpec.v). A proof of the stronger statement
   through this simulation would need to preserve alpha-equivalence of the
   stored code, not just code_eqb. It is not stated here.

   NO CLIENT KNOWN TODAY NEEDS IT. The exit predicates considered here in
   the proofs about Simplify read an exit by its continuation, its values
   and its static environment, and of the static environment they read
   the statically allocated values (through values_of_subkinds, which
   reads those only: values_of_subkinds_same_values,
   FlambdaSubkindProofs.v) and, at the start of a run there, what
   typing_env_satisfied_strictly reads, whose functions read no code of
   the static environment (by reading their definitions: no lemma says
   it), with a condition on that start that they choose. That condition
   may read code, and must itself respect the matching relation: nothing
   here says that a condition chosen at will does. [world_match] gives
   them the same continuation, values, heap and read record and the same
   statically allocated values, and code that the comparison accepts, not
   necessarily identical code: so each of their predicates is moved along
   the relation here once its own lemma says that it reads the static
   environment only so. Where they compare worlds by equality,
   [world_match] does not give it. An argument that lifts a comparison of
   terms along these relations must show that the comparison respects
   matching of the source term's exit world and of any exit world carried
   by its result, as appropriate to the term being changed; this file
   proves no such lemma.

   The proofs are in FlambdaAlphaExitsProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaExitWorldSpec FlambdaAlphaSpec
  FlambdaCompareSpec.
Import ListNotations.

(* Code paired id for id, entry for entry, the same up to its bound names
   by the comparison. *)
Definition statics_code_match (statics statics' : static_env) : Prop :=
  Forall2
    (fun ic ic' => fst ic = fst ic' /\ code_eqb (snd ic) (snd ic') = true)
    (static_code statics) (static_code statics').

(* Two exit worlds: the same continuation, values, heap and read record,
   the same statically allocated values, and matched code. *)
Definition world_match (w w' : exit_world) : Prop :=
  exit_cont w = exit_cont w'
  /\ exit_values w = exit_values w'
  /\ exit_heap w = exit_heap w'
  /\ exit_reads w = exit_reads w'
  /\ static_values (exit_statics w) = static_values (exit_statics w')
  /\ statics_code_match (exit_statics w) (exit_statics w').

(* From one start, an exit of a term gives an exit of an alpha-equivalent
   term in a matching world (and back, by Alpha_sym). *)
Definition exits_world_match_statement : Prop :=
  forall (e e' : expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record) (w : exit_world),
    alpha_equivalent e e' ->
    exits_world (State e vars conts statics hp rd) w ->
    exists w' : exit_world,
      exits_world (State e' vars conts statics hp rd) w'
      /\ world_match w w'.
