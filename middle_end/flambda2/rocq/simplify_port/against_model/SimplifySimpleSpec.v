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


(* THE SIMPLES OF A TERM ARE READ RIGHT: two statements, of
   [simplify_simple] and of [simplify_simples] of Simplify
   (Simplify_simple.v).

   REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE
   STATED COVERAGE AND CONDITIONS: each of them assumes
   [type_simple_in_term] of [simples] (coverage and conditions: the
   simple that reads as the tagged 0 and the empty environment, with the
   outer kind of a type preserved), which fails as specified in its
   entry (README.md, the section CLAIMS THAT DO NOT HOLD OF THE
   COMPILER). A reading outside an entry's coverage and conditions is
   not classified by that entry; another entry may still apply.

   ON RUNS: reach not shown. On runs of Simplify on the tree's test
   units (a count outside this tree, version 7 of the tester's table, at
   the default flags: 975 units simplified), [simplify_simple] is called
   42149 times (Simplify's own calls, excluding calls made by the
   checker, as version 21 of the tester's table gives them, with the
   bound 33000 on the checker's work in a unit), and no premise of
   either statement is decided on those calls.

   Under the readings and the groups [accumulator]
   (SimplifyAccumulatorContractsSpec.v) and [simples]
   (SimplifySimpleContractsSpec.v): if the accumulator reads as [tenv],
   a simple reads as [arg_m], the model's environment has it
   ([mem_simple None tenv arg_m = true]), and [simplify_simple] returns
   a type and a simple, they read as the type and the canonical element
   that the model's [Typing_env.type_simple_in_term_exn] answers for
   [arg_m] at the same name mode. At the normal mode, where [arg_m] is
   bound at that mode, that is the model's [argument_type] and
   [canonical_in_terms]. The second statement says it of a list, at the
   normal mode, in the form that a caller takes.

   WHAT A CALLER DOES WITH IT. A theorem of a primitive takes
   [argument_type] of each argument, a premise of the model's
   statements of primitives (FlambdaSimplifyPrimitivesSpec.v). One that
   puts the canonical elements for the arguments takes
   [canonical_in_terms], the premise of
   [let_prim_canonical_statement] (FlambdaSimplifyPrimitivesSpec.v),
   [apply_cont_canonical_statement] and [let_simple_canonical_statement]
   (FlambdaTypingEnvRefinementSpec.v).

   A PREMISE FROM THE CALLER: that [arg_m] is bound at the normal mode
   ([mem_simple]). Simplify does not test it, and the model's canonical
   element at that mode may exist where the simple itself is not bound
   at it. It is membership at that name mode in the MODEL's
   environment that the accumulator reads as; the compiler's own scope
   of the term, under an arbitrary reading, does not give it.

   NOT COVERED (a premise of the first statement): a simple that the
   model's environment has not ([mem_simple None]), as a name of
   another compilation unit, of which the compiler answers and the
   model, which has one unit, does not (the field
   [type_simple_in_term]). The second statement needs no such
   premise: it follows from the one at the normal mode.

   NOT SAID: that [simplify_simple] returns (where the environment
   knows no canonical element it stops with a fatal error). The limits
   of every theorem over the contracts are in the head of
   SimplifyContractsSpec.v.

   The proofs are in SimplifySimpleProofs.v. This file follows no file
   of the compiler. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require FlambdaModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvRefinementSpec
  FlambdaSimplifyPrimitivesSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_simple.
From SimplifyPort.decl Require Downwards_acc Flambda2_types Name_mode
  Simple.
From SimplifyPortAgainstModel Require Export SimplifySimpleContractsSpec.

(* [simplify_simple] at any name mode [mode]; and, at the normal mode,
   for a simple bound at it, the two premises of the model's
   statements. *)
Definition simplify_simple_correct_statement : Prop :=
  forall R : readings,
    accumulator R -> simples R ->
    forall (dacc : DA.t) (simple : Simple.t)
      (mode : SimplifyPort.decl.Name_mode.t)
      (tenv : FlambdaTypingEnv.Typing_env.t) (arg_m : FlambdaModel.simple),
      accumulator_reads R dacc tenv ->
      simple_reads R simple arg_m ->
      FlambdaTypingEnv.Typing_env.mem_simple None tenv arg_m = true ->
      if_returns (SimplifyPort.Simplify_simple.simplify_simple dacc simple mode)
        (fun answer : T.t * Simple.t =>
           exists (ty_m : FlambdaTypeGrammar.flambda_type)
             (c_m : FlambdaModel.simple),
             type_reads R (fst answer) ty_m
             /\ simple_reads R (snd answer) c_m
             /\ FlambdaTypingEnv.Typing_env.type_simple_in_term_exn tenv
                  (Some (name_mode_of mode)) arg_m
                = Some (Some (ty_m, c_m))
             /\ (mode = SimplifyPort.decl.Name_mode.normal ->
                 FlambdaTypingEnv.Typing_env.mem_simple
                   (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
                 = true ->
                 FlambdaSimplifyPrimitivesSpec.argument_type tenv arg_m ty_m
                 /\ FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv
                      arg_m c_m)).

(* [simplify_simples] of a list of simples that read as [args_m], each
   bound at the normal mode: the types and the simples of the result
   read as lists of which the types are the types of the arguments and
   the simples their canonical elements. *)
Definition simplify_simples_correct_statement : Prop :=
  forall R : readings,
    accumulator R -> simples R ->
    forall (dacc : DA.t) (args : list Simple.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (args_m : list FlambdaModel.simple),
      accumulator_reads R dacc tenv ->
      Forall2 (simple_reads R) args args_m ->
      Forall
        (fun arg_m =>
           FlambdaTypingEnv.Typing_env.mem_simple
             (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
           = true)
        args_m ->
      if_returns (SimplifyPort.Simplify_simple.simplify_simples dacc args)
        (fun result =>
           exists (tys_m : list FlambdaTypeGrammar.flambda_type)
             (canonicals_m : list FlambdaModel.simple),
             Forall2 (type_reads R)
               (SimplifyPort.Simplify_simple.simple_tys result) tys_m
             /\ Forall2 (simple_reads R)
                  (SimplifyPort.Simplify_simple.simples result) canonicals_m
             /\ Forall2 (FlambdaSimplifyPrimitivesSpec.argument_type tenv)
                  args_m tys_m
             /\ Forall2 (FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv)
                  args_m canonicals_m).
