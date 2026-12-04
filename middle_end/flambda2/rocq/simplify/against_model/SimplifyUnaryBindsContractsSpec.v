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

(* THE BINDING OF THE VARIABLE OF A RESULT OF [SPR.create_unknown]: one
   group of contracts, [unary_binders], that the theorems of
   SimplifyUnaryBindsSpec.v take, beside the groups of
   SimplifyContractsSpec.v, SimplifyUnaryKindsContractsSpec.v,
   SimplifyBindingSpec.v and SimplifyResultBindsSpec.v. As there, A
   CONTRACT IS ASSUMED, NOT PROVED, each field has one line of what it
   says and one line of evidence that begins ASSUMED, and the lines are
   under middle_end/flambda2/ of the tree of this commit.

   Why. The field [make_unknown] of SimplifyUnaryContractsSpec.v says
   what type the accumulator of the result has for the variable. The
   [Let] needs more (SimplifyBindingSpec.v): that the accumulator reads
   as an environment under which a run starts once the defining
   expression has run. The theorem [add_variable_starts] of
   SimplifyBindingProofs.v gives that of what [DA.add_variable]
   returns. The field [create_unknown_adds] says that
   [SPR.create_unknown] gives the result the accumulator that
   [DA.add_variable] returns on a type that [T.unknown] of the kind
   returns, so that what is known of the one is known of the other. It
   writes out no call of the compiler as a program: its premise is on
   the two declared calls ([if_returns] nested), for every property of
   what [DA.add_variable] returns. IT IS NOT VACUOUS IN THE BAD
   DIRECTION ONLY IF [T.unknown] RETURNS: where [T.unknown] of the kind
   never returns, the premise holds of every property, and the field
   says that [SPR.create_unknown] never returns either, which is what
   the compiler's text does. The field [type_unknown] says what
   [T.unknown] returns: a type that reads as the model's unknown type
   of the kind, which the proofs take to show the premise.

   This file follows no file of the compiler: the lines that it names
   as read are named, and none is taken. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2Types Require FlambdaTypeGrammar.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Bound_var Downwards_acc Flambda
  Flambda2_types Flambda_kind Or_invalid Simplified_named
  Simplify_primitive_result.
From SimplifyPortAgainstModel Require Export SimplifyUnaryKindsContractsSpec.
Import ListNotations.

Record unary_binders (R : readings) : Prop := {
  (* [T.unknown] of a kind returns a type that reads as the model's
     unknown type of that kind ([kind_of_compiler]). *)
  (* ASSUMED. Read: types/grammar/more_type_creators.ml 21 to 37
     ([unknown] of each kind: the unknown type of that kind). Tested:
     a test outside this tree ran [T.unknown] at each of the 15 kinds
     of the compiler: what it returns reads, by the tests' converter,
     as the model's unknown type of [kind_of_compiler] of the kind, 15
     of 15; the control ([T.bottom] of the kind) fails 15 of 15. *)
  type_unknown :
    forall kind : K.t,
      if_returns (T.unknown kind)
        (fun ty =>
           type_reads R ty
             (FlambdaTypeGrammar.unknown (kind_of_compiler kind)));
  (* [SPR.create_unknown] at any kind: if, on each type that [T.unknown]
     of the kind returns, whatever [DA.add_variable] of the variable
     returns has the property [Q], then the accumulator of the result
     has it; the result is not Invalid, and its term is the term
     given. *)
  (* ASSUMED. Read: simplify/simplify_primitive_result.ml 51 to 54
     ([T.unknown] of the kind, [DA.add_variable] of the variable with
     that type, then [create] of the term, with the accumulator that
     [DA.add_variable] returned) and 27 to 33 ([create] puts that
     accumulator in the result, with [Ok] of the term). Tested: a test
     outside this tree ran [SPR.create_unknown] at the 64-bit width on
     4 accumulators, 15 kinds and 11 terms (5 simples, 6 primitives),
     3300 calls: in 2024 the result is [Simplified] with [Ok] of the
     term given, and its accumulator is, word for word, what
     [DA.add_variable] returns on [T.unknown] of the kind; in 1276
     neither returns (a new variable of another kind; a variable that
     the accumulator may have); none fails. Controls: against
     [T.bottom] of the kind, 1518 of 2024 accumulators differ; against
     another term, 2024 of 2024. The test does not see that the type
     inside [SPR.create_unknown] is another call of [T.unknown] than
     its own: the two are compared through the accumulators. *)
  create_unknown_adds :
    forall (dacc : DA.t) (x : Bound_var.t) (kind : K.t) (term : Named.t)
      (Q : DA.t -> Prop),
      if_returns (T.unknown kind)
        (fun ty => if_returns (DA.add_variable dacc x ty) Q) ->
      if_returns (SPR.create_unknown dacc x kind term)
        (fun r =>
           match r with
           | SimplifyPort.decl.Simplified_named.Simplified simplified =>
             Q (SPR.dacc simplified)
             /\ match SPR.simplified_named simplified with
                | SimplifyPort.decl.Or_invalid.Ok sn =>
                  is_the_term term
                    (SimplifyPort.decl.Simplified_named.named sn)
                | SimplifyPort.decl.Or_invalid.Invalid => False
                end
           | SimplifyPort.decl.Simplified_named.Rewritten _ => False
           end)
}.
