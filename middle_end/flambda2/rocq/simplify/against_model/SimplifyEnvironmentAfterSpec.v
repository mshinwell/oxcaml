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


(* TWO DEFINITIONS ABOUT THE ENVIRONMENT THAT FOLLOWS A [Let], AND
   NOTHING ELSE: no statement, no claim, nothing about a run of
   Simplify. They are in a file of their own so that the statement of
   the binding of a variable (SimplifyBindingFullySpec.v) and the
   units that follow it take them without the forms of a [Let].

   - [knows_names_of tenv tenv']: the environment [tenv'] knows every
     name that [tenv] knows, at any name mode. WHAT FOR: the way down
     of the top asks that the environment of each new use of a
     continuation knows the names of the environment where the term
     is ([uses_know], SimplifyExprFormsSpec.v). The body of a [Let]
     gives that of the environment after the [Let]; so the [Let]
     needs this of the two environments.
   - [let_starts_all good good' tenv x kind d tenv']: [tenv'] follows
     the [Let] ([let_starts], FlambdaModelExitsSpec.v) at the two
     properties with any list of outer places kept ([within_all]),
     for every list that [tenv] knows ([outers_known]). WHAT FOR: the
     way down of the top says the exits of a term with every such
     list kept ([exits_shown_all]), and the model's rule for the exits
     of a [Let] asks [let_starts] at the property that is kept. So a
     [Let] needs it at every list, OF THE ONE ENVIRONMENT THAT ITS
     BODY IS RUN UNDER. With the list of no place it is [let_starts]
     at the two properties.

   No REACH line: two definitions about typing environments, and no
   statement; nothing here is about a run of Simplify. This file
   follows no file of the compiler, and names nothing of the Rocq
   text of Simplify. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPortAgainstModel Require Export FlambdaModelExitsSpec.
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
