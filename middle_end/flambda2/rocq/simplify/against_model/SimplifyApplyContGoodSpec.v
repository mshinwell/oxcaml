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

(* The way down for [Apply_cont] has two premises on [good]
   (SimplifyApplyContSpec.v). The first, [good_meet_valued], requires
   [good] to imply that the static environment is valid and that no name
   under a [Get_tag] relation in the typing environment holds an
   immediate. The second, [good_kept_by_meets], states when [good] carries
   over to a new typing environment and valuation, with the same static
   environment. README.md explains the term way down.

   The property that is always false meets both premises trivially.
   [with_tags] (FlambdaModelExitsSpec.v) adds the tag condition to a
   property. Both premises hold of [with_tags statics_are_valid]. Since
   [good_always] is always true, [with_tags good_always] asks only the tag
   condition. It meets the second premise but not the first, because it
   does not imply that the static environment is valid. The proofs are in
   SimplifyApplyContGoodProofs.v. None of these statements is about a run of
   Simplify. *)

From OxCamlFlambda2 Require FlambdaClosuresSpec.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec.
From SimplifyAgainstModel Require Export SimplifyApplyContSpec.

(* The static environment is valid. *)
Definition statics_are_valid
    : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
      FlambdaSemanticsStateSpec.env -> Prop :=
  fun _ statics _ => FlambdaClosuresSpec.statics_valid statics.

Definition valid_with_tags_meet_valued_statement : Prop :=
  good_meet_valued (with_tags statics_are_valid).

Definition valid_with_tags_kept_by_meets_statement : Prop :=
  good_kept_by_meets (with_tags statics_are_valid).

Definition always_tags_kept_by_meets_statement : Prop :=
  good_kept_by_meets (with_tags good_always).
