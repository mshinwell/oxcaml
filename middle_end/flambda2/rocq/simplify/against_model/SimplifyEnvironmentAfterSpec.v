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

(* This file gives two definitions about the typing environment after a
   [Let], and no theorem. It follows no file of the compiler and names nothing
   of the Rocq text of Simplify. It stands apart so that the theorem about
   binding a variable (SimplifyBindingFullySpec.v) and the files after it can
   use the definitions without the forms of a [Let]. README.md explains the
   terms model, Rocq text of Simplify, the way down, [good] and [good'].

   - [knows_names_of tenv tenv'] says that [tenv'] binds every name that
     [tenv] binds, regardless of name mode. The way down asks that the
     environment of each new use of a continuation binds the names of the
     environment of the term ([uses_know], SimplifyExprFormsSpec.v). The body
     of a [Let] gives this for the environment after the [Let], so the [Let]
     needs [knows_names_of] from the environment before it to the one after.
   - [let_starts_all good good' tenv x kind d tenv'] says that [let_starts]
     (FlambdaModelExitsSpec.v) holds of [tenv'] at [good] and [good'] with
     each list of outer places kept ([within_all]). An outer place is a pair
     of a typing environment and saved values of variables. Keeping it asks
     that the valuation still strictly satisfy that environment and agree with
     the saved values of the variables that may occur in terms there. The
     lists are those of [outers_known]: their environments are well formed and
     [tenv] binds every variable that they bind. The way down states the exits
     of a term with every such list kept ([exits_shown_all]). The model's rule
     for the exits of a [Let] asks [let_starts] with the list kept, so a [Let]
     needs [let_starts_all] for the environment that its body runs under. With
     the empty list it is [let_starts] at [good] and [good']. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyAgainstModel Require Export FlambdaModelExitsSpec.
Import ListNotations.

Definition knows_names_of (tenv tenv' : Typing_env.t) : Prop :=
  forall n : name,
    Typing_env.mem None tenv n = true -> Typing_env.mem None tenv' n = true.

Definition let_starts_all
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x : variable) (kind : flambda_kind) (d : named)
    (tenv' : Typing_env.t) : Prop :=
  forall outers : list (Typing_env.t * env),
    outers_known tenv outers ->
    let_starts (within_all good outers) (within_all good' outers) tenv x
      kind d tenv'.
