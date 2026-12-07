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


(* The two theorems here, proved in SimplifySimpleProofs.v, are about
   [simplify_simple] and [simplify_simples] (Simplify_simple.v), which give
   the type and the canonical element of a simple of a term. README.md
   explains the terms reading, contract, model, Rocq text of Simplify and
   accumulator.

   Both theorems assume the groups of contracts [accumulator]
   (SimplifyAccumulatorContractsSpec.v) and [simples]
   (SimplifySimpleContractsSpec.v). They assume that, if the calls that fetch
   the typing environment of [dacc] return, it has the reading [tenv]
   ([accumulator_reads]). The first theorem also assumes that [tenv] binds
   [arg_m], the reading of the simple. If [simplify_simple] returns a type
   and a simple, they have as readings the type and the canonical element
   that the model's [Typing_env.type_simple_in_term_exn] answers for [arg_m]
   at the same name mode. At the normal name mode, for a simple bound at that
   mode in [tenv], these give [argument_type], a premise of the model's
   statements of primitives (FlambdaSimplifyPrimitivesSpec.v), and
   [canonical_in_terms], a premise of [let_prim_canonical_statement],
   [apply_cont_canonical_statement] and [let_simple_canonical_statement].
   The second theorem gives these of a list of simples, and assumes that each
   is bound at the normal name mode in [tenv]; Simplify does not test that. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require FlambdaTermLanguage.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvRefinementSpec
  FlambdaSimplifyPrimitivesSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_simple.
From Simplify.decl Require Downwards_acc Flambda2_types Name_mode
  Simple.
From SimplifyAgainstModel Require Export SimplifySimpleContractsSpec.

(* The theorem holds at any name mode [mode]. The last conjunct gives, at
   the normal name mode and for a simple bound at it, the premises
   [argument_type] and [canonical_in_terms] of the model's statements. *)
Definition simplify_simple_correct_statement : Prop :=
  forall R : readings,
    accumulator R -> simples R ->
    forall (dacc : DA.t) (simple : Simple.t)
      (mode : Simplify.decl.Name_mode.t)
      (tenv : FlambdaTypingEnv.Typing_env.t) (arg_m : FlambdaIdentifiers.simple),
      accumulator_reads R dacc tenv ->
      simple_reads R simple arg_m ->
      (* CR-someday mshinwell: This premise leaves out a simple that [tenv]
         does not bind, such as a name of another compilation unit: the
         compiler answers a type for it, and the model, which has one unit,
         does not. *)
      FlambdaTypingEnv.Typing_env.mem_simple None tenv arg_m = true ->
      if_returns (Simplify.Simplify_simple.simplify_simple dacc simple mode)
        (fun answer : T.t * Simple.t =>
           exists (ty_m : FlambdaTypeGrammar.flambda_type)
             (c_m : FlambdaIdentifiers.simple),
             type_reads R (fst answer) ty_m
             /\ simple_reads R (snd answer) c_m
             /\ FlambdaTypingEnv.Typing_env.type_simple_in_term_exn tenv
                  (Some (name_mode_of mode)) arg_m
                = Some (Some (ty_m, c_m))
             (* CR-someday mshinwell: The two properties below cover only
                the normal name mode and simples whose reading [tenv] binds
                at that mode. A canonical element may exist there even for a
                simple that is not bound there. *)
             /\ (mode = Simplify.decl.Name_mode.normal ->
                 FlambdaTypingEnv.Typing_env.mem_simple
                   (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
                 = true ->
                 FlambdaSimplifyPrimitivesSpec.argument_type tenv arg_m ty_m
                 /\ FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv
                      arg_m c_m)).

(* [simplify_simples] of simples with the readings [args_m], each bound at
   the normal name mode in [tenv]: the types and simples of the result have
   as readings the types and canonical elements of the arguments. *)
Definition simplify_simples_correct_statement : Prop :=
  forall R : readings,
    accumulator R -> simples R ->
    forall (dacc : DA.t) (args : list Simple.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (args_m : list FlambdaIdentifiers.simple),
      accumulator_reads R dacc tenv ->
      Forall2 (simple_reads R) args args_m ->
      (* CR-someday mshinwell: This premise leaves out lists in which the
         reading of a simple is not bound in [tenv] at the normal name
         mode. *)
      Forall
        (fun arg_m =>
           FlambdaTypingEnv.Typing_env.mem_simple
             (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
           = true)
        args_m ->
      if_returns (Simplify.Simplify_simple.simplify_simples dacc args)
        (fun result =>
           exists (tys_m : list FlambdaTypeGrammar.flambda_type)
             (canonicals_m : list FlambdaIdentifiers.simple),
             Forall2 (type_reads R)
               (Simplify.Simplify_simple.simple_tys result) tys_m
             /\ Forall2 (simple_reads R)
                  (Simplify.Simplify_simple.simples result) canonicals_m
             /\ Forall2 (FlambdaSimplifyPrimitivesSpec.argument_type tenv)
                  args_m tys_m
             /\ Forall2 (FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv)
                  args_m canonicals_m).
