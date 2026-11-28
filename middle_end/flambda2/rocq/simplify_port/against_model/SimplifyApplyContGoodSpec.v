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

(* AN INSTANCE OF THE PREMISES ON [good] of the way down
   (SimplifyApplyContSpec.v): [good := False] meets them trivially; the
   instance that matters is a property that the model's judgements use,
   [with_tags] (FlambdaModelExitsSpec.v) of the property that the
   static environment is valid. Both premises hold of it. Of [with_tags
   good_always] the second holds and the first does not: the claims of
   [T.meet] ask a valid static environment. The facts are NOT SHOWN TO
   HOLD JOINTLY of one native instance: no instance of a whole run, in
   which every premise of the way down holds, is given.

   No REACH line: statements about properties of the model's judgements
   and the premises on [good] of the way down; no statement here is
   about a run of Simplify. The proofs are in
   SimplifyApplyContGoodProofs.v. This file follows no file of the
   compiler. *)

From OxCamlFlambda2 Require FlambdaClosuresSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec.
From SimplifyPortAgainstModel Require Export SimplifyApplyContSpec.

(* The static environment is valid. *)
Definition statics_are_valid
    : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
      FlambdaSemanticsSpec.env -> Prop :=
  fun _ statics _ => FlambdaClosuresSpec.statics_valid statics.

Definition valid_with_tags_meet_valued_statement : Prop :=
  good_meet_valued (with_tags statics_are_valid).

Definition valid_with_tags_kept_by_meets_statement : Prop :=
  good_kept_by_meets (with_tags statics_are_valid).

Definition always_tags_kept_by_meets_statement : Prop :=
  good_kept_by_meets (with_tags good_always).
