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

(* This file declares the contracts of the environment of a use of a
   continuation: claims about the compiler that the theorem about
   [compute_use_env_with_ids] of Join_points.v (SimplifyJoinUseEnvSpec.v)
   assumes, beside the groups of SimplifyJoinContractsSpec.v and
   SimplifyJoinDefineContractsSpec.v.
   README.md explains the terms contract, declared function, reading, Rocq
   text of Simplify and runs as a text. DE stands for Downwards_env.

   There are two groups, whose fields are unproved claims.
   - [use_texts]: if [One_continuation_use.env_at_use u] returns, its
     result is the environment in [ocu_text X u]. If
     [One_continuation_use.arg_types u] returns, its result is the list of
     argument types in that record.
   - [use_denv_texts]: the declared functions [DE.with_replay_history] and
     [DE.map_typing_env] run as their Rocq texts ([runs_as_text],
     SimplifyExprContractsSpec.v) through [de_text], which gives a
     downwards environment as the Rocq record of the text.

   The evidence for each field is that its Rocq text was read beside its
   OCaml source, line by line, and that the two do the same. Each field
   cites the lines: those of the OCaml source are under middle_end/flambda2/
   of this tree, and those of the Rocq text are under the folder of the
   Rocq text of Simplify. The file follows no compiler source file and
   takes no line from one. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.env.Downwards_env Simplify.env.One_continuation_use.
From Simplify.decl Require Downwards_env Flambda2_types
  One_continuation_use Replay_history.
From SimplifyAgainstModel Require Export SimplifyExprContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The functions of a use                                                *)
(* ======================================================================== *)

Record use_texts (X : expr_readings) : Prop := {
  (* An environment that [One_continuation_use.env_at_use u] returns is the
     environment of the record [ocu_text X u]. Rocq text:
     env/One_continuation_use.v line 81 (the projection); OCaml source:
     simplify/env/one_continuation_use.ml line 44. *)
  use_env_at_use :
    forall u : Simplify.decl.One_continuation_use.t,
      if_returns (Simplify.decl.One_continuation_use.env_at_use u)
        (fun denv =>
           denv = Simplify.env.One_continuation_use.env (ocu_text X u));
  (* A list that [One_continuation_use.arg_types u] returns is the list of
     types of the record [ocu_text X u]. The Rocq text has no separate
     definition for it and uses the projection of the field of the record
     (env/One_continuation_use.v line 42; lines 76 to 78 say why). OCaml
     source: simplify/env/one_continuation_use.ml line 42. *)
  use_arg_types :
    forall u : Simplify.decl.One_continuation_use.t,
      if_returns (Simplify.decl.One_continuation_use.arg_types u)
        (fun tys =>
           tys
           = Simplify.env.One_continuation_use.arg_types (ocu_text X u))
}.

(* ======================================================================== *)
(* 2. Two functions of the downwards environment, as their texts            *)
(* ======================================================================== *)

Record use_denv_texts (X : expr_readings) : Prop := {
  (* [DE.with_replay_history] runs as its text. Rocq text:
     env/Downwards_env.v lines 1941 to 1950; OCaml source:
     simplify/env/downwards_env.ml lines 773 to 782. *)
  text_de_with_replay_history :
    forall (replay : option (Simplify.decl.Replay_history.t * bool))
      (denv : Simplify.decl.Downwards_env.t),
      runs_as_text
        (Simplify.decl.Downwards_env.with_replay_history replay denv)
        (de_text X)
        (Simplify.env.Downwards_env.with_replay_history replay
           (de_text X denv));
  (* [DE.map_typing_env] runs as its text. Rocq text: env/Downwards_env.v
     lines 1172 to 1175, and lines 1167 to 1169 for [with_typing_env], which
     it calls; OCaml source: simplify/env/downwards_env.ml lines 544 and
     542. *)
  text_de_map_typing_env :
    forall (denv : Simplify.decl.Downwards_env.t)
      (f : Simplify.decl.Flambda2_types.Typing_env.t ->
           M Simplify.decl.Flambda2_types.Typing_env.t),
      runs_as_text (Simplify.decl.Downwards_env.map_typing_env denv f)
        (de_text X)
        (Simplify.env.Downwards_env.map_typing_env (de_text X denv) f)
}.
