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

(* This file declares the group of contracts [unary_binders], about the
   binding of the result variable by [SPR.create_unknown], which several
   theorems of SimplifyUnaryBindsSpec.v assume. README.md explains the terms
   reading, contract and [if_returns]. The fields are unproved claims about
   the compiler; the lines that they cite are under middle_end/flambda2/.

   A [Let] needs a reading of the result's accumulator under which a run
   starts once the defining expression has run. The theorem
   [add_variable_starts] (SimplifyBindingProofs.v) gives one for the
   accumulator that [DA.add_variable] returns, and [create_unknown_adds]
   carries it over to [SPR.create_unknown]; the proofs show its premise from
   [type_unknown]. Where [T.unknown] never returns, that premise holds of
   every property, and the field says that [SPR.create_unknown] never returns
   either, as in the compiler's text. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2Types Require FlambdaTypeGrammar.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Bound_var Downwards_acc Flambda
  Flambda2_types Flambda_kind Or_invalid Simplified_named
  Simplify_primitive_result.
From SimplifyAgainstModel Require Export SimplifyUnaryKindsContractsSpec.
Import ListNotations.

Record unary_binders (R : readings) : Prop := {
  (* If [T.unknown] of a kind returns a type, the type has as a reading the
     model's unknown type of that kind ([kind_of_compiler]). Read:
     types/grammar/more_type_creators.ml 21 to 37, the unknown type of each
     kind. *)
  type_unknown :
    forall kind : K.t,
      if_returns (T.unknown kind)
        (fun ty =>
           type_reads R ty
             (FlambdaTypeGrammar.unknown (kind_of_compiler kind)));
  (* If [DA.add_variable] of the variable returns only accumulators with [Q]
     on each type that [T.unknown] of the kind returns, a result of
     [SPR.create_unknown] is [Simplified], with [Q] of its accumulator and an
     [Ok] term. For a simple or a primitive, [is_the_term] makes that term the
     term given, with the same debugging information. Read:
     simplify/simplify_primitive_result.ml 51 to 54, which call the two
     functions and then [create], and 27 to 33, which are [create]. *)
  create_unknown_adds :
    forall (dacc : DA.t) (x : Bound_var.t) (kind : K.t) (term : Named.t)
      (Q : DA.t -> Prop),
      if_returns (T.unknown kind)
        (fun ty => if_returns (DA.add_variable dacc x ty) Q) ->
      if_returns (SPR.create_unknown dacc x kind term)
        (fun r =>
           match r with
           | Simplify.decl.Simplified_named.Simplified simplified =>
             Q (SPR.dacc simplified)
             /\ match SPR.simplified_named simplified with
                | Simplify.decl.Or_invalid.Ok sn =>
                  is_the_term term
                    (Simplify.decl.Simplified_named.named sn)
                | Simplify.decl.Or_invalid.Invalid => False
                end
           | Simplify.decl.Simplified_named.Rewritten _ => False
           end)
}.
