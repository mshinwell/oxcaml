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

(* CR mshinwell: the one definition of this file, [cue_update_text],
   writes out, with the map of the uses named, lines 169 to 180 of
   env/Continuation_uses_env.v, Simplify's Rocq text. That file follows
   middle_end/flambda2/simplify/env/continuation_uses_env.ml and carries
   its header. This file has the MIT header of the files written for
   these proofs; the transcription rule gives that donor's
   LGPL 2.1/linking-exception notice. Are additional donor credits
   needed for the lines written out? *)

(* THE TEXT OF THE UPDATE OF THE USES OF A CONTINUATION, as the module
   [Text] of SimplifyRecordUseStatesSpec.v (which names it by
   [Module Text := SimplifyRecordUseStatesText.Text]): [cue_update_text],
   the text of env/Continuation_uses_env.v, Simplify's Rocq text, at the
   lines named, with the names of that file. The keeps of the call that
   takes it are in SimplifyRecordUseStatesSpec.v. The lines written out
   are of Simplify's Rocq text, which follows a file of the compiler (the
   CR above). *)

From SimplifyPort Require Import Port_monad.
From SimplifyPort.decl Require Continuation Continuation_uses
  Flambda_arity One_continuation_use.

Module Text.
Module Continuation := SimplifyPort.decl.Continuation.
Module Continuation_uses := SimplifyPort.decl.Continuation_uses.

(* env/Continuation_uses_env.v 169 to 180, with the map of the uses
   named. *)
Definition cue_update_text (cont : Continuation.t)
    (arity : SimplifyPort.decl.Flambda_arity.t_Unarized)
    (use : SimplifyPort.decl.One_continuation_use.t)
    (uses_map : Continuation.Map.t Continuation_uses.t)
    : M (Continuation.Map.t Continuation_uses.t) :=
  Continuation.Map.update cont
    (fun o =>
      match o with
      | None =>
        let* uses := Continuation_uses.create cont arity in
        let! tmp1 := Continuation_uses.add_use uses use in
        ret (Some tmp1)
      | Some uses =>
        let! tmp1 := Continuation_uses.add_use uses use in
        ret (Some tmp1)
      end)
    uses_map.

End Text.
