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

(* This file declares [inline_use_readings], a reading of the one use of a
   continuation whose handler Simplify inlines on the way up. README.md
   explains the terms reading, model, the way down and the way up.

   The entry [Linearly_used_and_inlinable] of the upwards environment
   (Continuation_in_env.v) holds no identifier and no environment of that
   use. At the use, the downward accumulator of creation ([creation_dacc])
   no longer holds a use of the continuation. Statements about the way up
   use [inlined_use] to identify that use when the reading is present.

   The record has no laws. Statements take a record at each state, as they
   take the other readings, and each statement says what it requires of
   the record, for example [answers_related_at_use]
   (SimplifyLetContAnswersAtUseSpec.v). *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require FlambdaTermLanguage.
From OxCamlFlambda2Types Require FlambdaTypingEnv.
From Simplify.decl Require Apply_cont_rewrite_id Continuation Upwards_acc.

Record inline_use_readings : Type := {
  (* When present, the rewrite identifier of the one use of a continuation
     with an entry to inline, and readings in the model of the typing
     environment and the arguments of that use on the way down. No
     statement of this folder gives a reading that identifies each inlined
     application with its use on the way down in a run of the compiler. *)
  inlined_use :
    Simplify.decl.Upwards_acc.t -> Simplify.decl.Continuation.t ->
    option
      (Simplify.decl.Apply_cont_rewrite_id.t
       * FlambdaTypingEnv.Typing_env.t * list FlambdaIdentifiers.simple)
}.
