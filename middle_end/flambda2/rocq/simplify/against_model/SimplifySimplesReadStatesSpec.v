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


(* The statements here say what the declared functions
   [Simplify_simple.simplify_simples] and [Simplify_simple.simplify_simple]
   return, in the form of the states; they are proved in
   SimplifySimplesReadStatesProofs.v. README.md explains the terms reading,
   claim of text, the form of the states, states of record and readings
   follow the states. On the way down of an [Apply_cont] Simplify calls
   [simplify_simples] on the arguments (Simplify_apply_cont_expr.v), and on
   the way down of a [Switch] it calls [simplify_simple] on the scrutinee
   (Simplify_switch_expr.v).

   - [simplify_simples_text_claim], [simplify_simple_text_claim]: the
     unproved claims that the two declared functions run as their texts.
   - [simplify_simples_read_states_statement],
     [simplify_simple_declared_states_statement]: what the two functions
     return, at the states of record.
   - [texts_give_simplify_simples_text_claim_statement],
     [switches_give_simplify_simple_text_claim_statement]: the groups
     [texts] and [switches] give the two claims.

   The statements about what the functions return assume [readings_follow],
   [normal_mode_claim], the function's own claim of text and, for the list,
   [fold_right_text_claim]. At the state of the call they assume that the
   calls of [simplify_simple0] are as [simples_calls] or [simple_calls]
   (SimplifySimplesCallsPortSpec.v) ask for the model's typing environment
   [tenv]. This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnvRefinementSpec
  FlambdaSimplifyPrimitivesSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_simple.
From Simplify.decl Require Downwards_acc Flambda2_types Name_mode Simple
  Simplify_simple.
From SimplifyAgainstModel Require Import SimplifyExprContractsSpec
  SimplifyApplyContSpec SimplifySwitchContractsSpec.
From SimplifyAgainstModel Require Export SimplifySimplesCallsPortSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The two claims of text                                                *)
(* ======================================================================== *)

(* The declared [Simplify_simple.simplify_simples] runs as its text, with
   its result converted to the record of the text by [simples_result_text].
   This repeats the field [text_simplify_simples] of [texts]
   (SimplifyExprContractsSpec.v). *)
Definition simplify_simples_text_claim : Prop :=
  forall (dacc : Simplify.decl.Downwards_acc.t)
    (simples : list Simplify.decl.Simple.t),
    runs_as_text
      (Simplify.decl.Simplify_simple.simplify_simples dacc simples)
      simples_result_text
      (Simplify.Simplify_simple.simplify_simples dacc simples).

(* The declared [Simplify_simple.simplify_simple] runs as its text. This
   repeats the field [text_simplify_simple] of [switches]
   (SimplifySwitchContractsSpec.v). *)
Definition simplify_simple_text_claim : Prop :=
  forall (dacc : Simplify.decl.Downwards_acc.t)
    (smp : Simplify.decl.Simple.t)
    (mode : Simplify.decl.Name_mode.t),
    runs_as_text
      (Simplify.decl.Simplify_simple.simplify_simple dacc smp mode)
      (fun p => p)
      (Simplify.Simplify_simple.simplify_simple dacc smp mode).

(* ======================================================================== *)
(* 2. What the declared [simplify_simples] returns                          *)
(* ======================================================================== *)

(* What the declared [simplify_simples] returns. If the readings [args_m]
   of the arguments may occur in terms of [tenv] at the normal name mode and
   satisfy [args_of_kinds], the simples returned have as readings canonical
   elements [args_m'] of the arguments, and the types returned have alias
   readings of those elements and readings of the kinds [ks_m] that satisfy
   [type_fits tenv]. *)
Definition simplify_simples_read_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings),
    readings_follow (record_states starts) Rs ->
    normal_mode_claim ->
    fold_right_text_claim ->
    simplify_simples_text_claim ->
    forall (dacc : Simplify.decl.Downwards_acc.t)
      (args : list Simplify.decl.Simple.t) (tenv : Typing_env.t)
      (ks_m : list flambda_kind),
      if_returns_okp (record_states starts)
        (simples_calls (record_states starts) Rs dacc args tenv)
        (dacc, args)
        (Simplify.decl.Simplify_simple.simplify_simples dacc args)
        (fun s r s' =>
           forall args_m : list simple,
             Forall2 (simple_reads (Rs s)) args args_m ->
             (* CR-someday mshinwell: The conclusion for the list covers only
                arguments whose readings may occur in terms of [tenv] at the
                normal name mode and satisfy [args_of_kinds]. *)
             Forall
               (fun arg_m =>
                  Typing_env.mem_simple
                    (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
                  = true)
               args_m ->
             args_of_kinds tenv args_m ks_m ->
             exists args_m' : list simple,
               Forall2 (simple_reads (Rs s'))
                 (Simplify.decl.Simplify_simple.simples r) args_m'
               /\ Forall2
                    (FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv)
                    args_m args_m'
               /\ Forall2 (alias_read (Rs s'))
                    (Simplify.decl.Simplify_simple.simple_tys r) args_m'
               /\ Forall2
                    (fun ty k =>
                       exists t : flambda_type,
                         type_reads (Rs s') ty t /\ type_fits tenv t
                         /\ kind t = k)
                    (Simplify.decl.Simplify_simple.simple_tys r) ks_m
               /\ Forall
                    (fun c =>
                       Typing_env.mem_simple
                         (Some FlambdaBindingTime.Name_mode.normal) tenv c
                       = true)
                    args_m').

(* ======================================================================== *)
(* 3. What the declared [simplify_simple] returns                           *)
(* ======================================================================== *)

(* What the declared [simplify_simple] returns at a name mode [mode]: the
   conclusion of [simplify_simple_states_statement]
   (SimplifySimplesCallsPortSpec.v), with the declared function in place of
   its text and [simplify_simple_text_claim] as a further premise. *)
Definition simplify_simple_declared_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings),
    readings_follow (record_states starts) Rs ->
    normal_mode_claim ->
    simplify_simple_text_claim ->
    forall (dacc : Simplify.decl.Downwards_acc.t)
      (smp : Simplify.decl.Simple.t)
      (mode : Simplify.decl.Name_mode.t) (tenv : Typing_env.t),
      if_returns_okp (record_states starts)
        (simple_calls (record_states starts) Rs dacc smp mode tenv)
        (dacc, smp, mode)
        (Simplify.decl.Simplify_simple.simplify_simple dacc smp mode)
        (fun s
           (answer :
             Simplify.decl.Flambda2_types.t * Simplify.decl.Simple.t)
           s' =>
           forall arg_m : simple,
             simple_reads (Rs s) smp arg_m ->
             (* CR-someday mshinwell: The conclusion covers only an argument
                whose reading [arg_m] satisfies
                [Typing_env.mem_simple None tenv]. *)
             Typing_env.mem_simple None tenv arg_m = true ->
             exists (ty_m : flambda_type) (c_m : simple),
               type_reads (Rs s') (fst answer) ty_m
               /\ simple_reads (Rs s') (snd answer) c_m
               /\ Typing_env.type_simple_in_term_exn tenv
                    (Some (name_mode_of mode)) arg_m
                  = Some (Some (ty_m, c_m))
               (* CR-someday mshinwell: The last two conjuncts are given
                  only at the normal name mode, for an argument that may
                  occur in terms of [tenv] at that mode. *)
               /\ (mode = Simplify.decl.Name_mode.normal ->
                   Typing_env.mem_simple
                     (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
                   = true ->
                   FlambdaSimplifyPrimitivesSpec.argument_type tenv arg_m
                     ty_m
                   /\ FlambdaTypingEnvRefinementSpec.canonical_in_terms
                        tenv arg_m c_m)).

(* ======================================================================== *)
(* 4. From the groups [texts] and [switches]                                *)
(* ======================================================================== *)

(* The group [texts] gives [simplify_simples_text_claim] by its field
   [text_simplify_simples], for every [X]. *)
Definition texts_give_simplify_simples_text_claim_statement : Prop :=
  forall X : expr_readings, texts X -> simplify_simples_text_claim.

(* The group [switches] gives [simplify_simple_text_claim] by its field
   [text_simplify_simple], for every [R], [X] and [S]. *)
Definition switches_give_simplify_simple_text_claim_statement : Prop :=
  forall (R : readings) (X : expr_readings) (S : switch_readings),
    switches R X S -> simplify_simple_text_claim.
