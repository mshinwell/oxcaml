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

(* THE USE OF A CONTINUATION WHOSE HANDLER IS TO BE INLINED: a reading
   that the compiler's data does not give.

   WHY. The entry [Linearly_used_and_inlinable] of the upwards
   environment (Continuation_in_env.v) holds the parameters, the rebuilt
   handler, its free names and its cost: no identifier of its one use and
   no environment of it. At the [Apply_cont] that is that use, the
   accumulator of creation holds no use of the continuation any more;
   what stands is that the simplified handler has one rewrite identifier,
   that of this [Apply_cont] (a test outside this tree, test 16). So the
   way up names the use by a reading.

   THE RECORD [inline_use_readings], beside [inline_readings]
   (SimplifyExprInlineReadingsSpec.v), which it does not change; indexed
   by the state where it is used, as the other readings are. Its one
   field is a FUNCTION. MEANT: for a continuation that has an entry to
   inline in the upwards environment of the accumulator, the rewrite
   identifier of its one use, and the typing environment and the
   arguments that the way down read at that use, as the model's. NO LAW
   IS ASKED OF IT HERE: a statement that uses it says what it asks (the
   relation of the answers, that the application of the model at that
   environment and those arguments starts the handler; a clause of the
   way up, that the reading is of its own identifier, environment and
   arguments). If it reads nothing, those statements say nothing. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require FlambdaModel.
From OxCamlFlambda2Types Require FlambdaTypingEnv.
From SimplifyPort.decl Require Apply_cont_rewrite_id Continuation Upwards_acc.

Record inline_use_readings : Type := {
  (* The use of the entry to inline of a continuation, if it reads: its
     rewrite identifier, the environment and the arguments read at it. *)
  inlined_use :
    SimplifyPort.decl.Upwards_acc.t -> SimplifyPort.decl.Continuation.t ->
    option
      (SimplifyPort.decl.Apply_cont_rewrite_id.t
       * FlambdaTypingEnv.Typing_env.t * list FlambdaModel.simple)
}.
