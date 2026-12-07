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


(* CR mshinwell: [gcoercion_calls] asks two calls, the coercion of a
   simple and then "is the identity" on the coercion answered, in the
   order of the compiler's text (Simplify_simple.v 59 and 60;
   simplify/simplify_simple.ml 28 and 29), over a machine. It is a
   predicate of these proofs, and not a transcription of that text
   as a function (PROVENANCE.md has the row). This file has the MIT
   header of an original file: are more credits owed? *)

(* This file defines, over a machine, two premises on calls in the form of a
   call after another ([glater_ok], SimplifyCodesSpec.v), and states two
   theorems about them, proved in SimplifySimplesCallsProofs.v. README.md
   explains the terms reading, contract, over a machine, anchored, [ok],
   held and [stays].

   [gtype_simple_calls] is the premise on a call of the typing of a simple;
   [gcoercion_calls] is the premise on a call of the coercion of a simple and
   the call of [is_id] on its answer. Each is taken at an anchor [s0] and asks
   something of every state with [ok] that comes after [s0] and holds the
   inputs. They repeat the fields [type_simple_in_term] and
   [coercion_of_reading] of the group [simples]
   (SimplifySimpleContractsSpec.v), which speak of
   [TE.type_simple_in_term_exn], [Simple.coercion] and [Coercion.is_id] at one
   reading. The typing premise takes the readings of its inputs at the state
   of the call and those of its answers at the state after. The model's
   function answers the canonical element and its alias type
   ([type_simple_in_term_exn] of FlambdaTypingEnv.v; types/env/typing_env.ml,
   lines 947 to 990, is the compiler's).

   The theorems [gtype_simple_all_gives_calls_statement] and
   [gcoercion_all_gives_calls_statement] say that the same sentences, assumed
   of the calls from every state with [ok] that holds their inputs, give the
   premises at every anchor. SimplifySimplesCallsPortSpec.v takes them at the
   machine of the text, at simplify/simplify_simple.ml, lines 25, 28, 29. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require FlambdaTermLanguage.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypingEnv.
From Simplify Require Import Port_monad.
From SimplifyAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec.

(* ======================================================================== *)
(* 1. The premise on a call of the typing of a simple                       *)
(* ======================================================================== *)

(* For each reading at [s] of the environment in which [mem_simple None]
   finds the reading at [s] of the simple given, the readings at [s'] of the
   type and simple answered are those that the model answers at [mode_m]. *)
Definition gtype_simple_typed {O : Type} {El_o : O -> Type} {O1 : Type}
    {El_o1 : O1 -> Type -> Type} {MC : machine}
    (te_c ty_c smp_c : code O O1) {Dacc BVar : Type}
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c)
         (El El_o El_o1 smp_c) BVar)
    (mode_m : FlambdaBindingTime.Name_mode.t) (te : El El_o El_o1 te_c)
    (smp : El El_o El_o1 smp_c) (s : m_state MC)
    (answer : El El_o El_o1 ty_c * El El_o El_o1 smp_c) (s' : m_state MC)
    : Prop :=
  forall (tenv : FlambdaTypingEnv.Typing_env.t)
    (arg_m : FlambdaIdentifiers.simple),
    r_env (Rs s) te tenv ->
    r_simple (Rs s) smp = Some arg_m ->
    FlambdaTypingEnv.Typing_env.mem_simple None tenv arg_m = true ->
    exists (ty_m : FlambdaTypeGrammar.flambda_type)
      (c_m : FlambdaIdentifiers.simple),
      FlambdaTypingEnv.Typing_env.type_simple_in_term_exn tenv
        (Some mode_m) arg_m
      = Some (Some (ty_m, c_m))
      /\ r_type (Rs s') (fst answer) = Some ty_m
      /\ r_simple (Rs s') (snd answer) = Some c_m.

(* Every return of [type_simple] on the inputs, from a state with [ok] that
   comes after [s0] and holds them, satisfies [gtype_simple_typed]. [mode_of]
   gives the model's name mode of a name mode. *)
Definition gtype_simple_calls (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC)
    (te_c mode_c ty_c smp_c : code O O1) {Dacc BVar : Type}
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c)
         (El El_o El_o1 smp_c) BVar)
    (mode_of : El El_o El_o1 mode_c -> FlambdaBindingTime.Name_mode.t)
    (type_simple :
       El El_o El_o1 te_c -> option (El El_o El_o1 mode_c) ->
       El El_o El_o1 smp_c ->
       m_comp MC (El El_o El_o1 ty_c * El El_o El_o1 smp_c))
    (te : El El_o El_o1 te_c) (mode : El El_o El_o1 mode_c)
    (smp : El El_o El_o1 smp_c) (s0 : m_state MC) : Prop :=
  glater_ok St s0 (te, mode, smp) (type_simple te (Some mode) smp)
    (gtype_simple_typed te_c ty_c smp_c Rs (mode_of mode) te smp).

(* ======================================================================== *)
(* 2. The premise on a call of the coercion of a simple                     *)
(* ======================================================================== *)

(* One return [co] of the coercion, from [s] to [s1]: if the simple has a
   reading at [s], [is_id] on [co] answers [true] wherever it returns from a
   state with [ok] that comes after [s1] and holds [co]. *)
Definition gcoercion_is_id {O : Type} {El_o : O -> Type} {O1 : Type}
    {El_o1 : O1 -> Type -> Type} {MC : machine}
    (St : @gstates O El_o O1 El_o1 MC) (smp_c co_c : code O O1)
    {Dacc Te Ty BVar : Type}
    (Rs : m_state MC -> greadings Dacc Te Ty (El El_o El_o1 smp_c) BVar)
    (is_id : El El_o El_o1 co_c -> m_comp MC bool)
    (smp : El El_o El_o1 smp_c) (s : m_state MC)
    (co : El El_o El_o1 co_c) (s1 : m_state MC) : Prop :=
  forall c_m : FlambdaIdentifiers.simple,
    r_simple (Rs s) smp = Some c_m ->
    glater_ok St s1 co (is_id co) (fun _ b _ => b = true).

(* Every return of [coercion] on the simple, from a state with [ok] that
   comes after [s0] and holds it, satisfies [gcoercion_is_id]. *)
Definition gcoercion_calls (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (smp_c co_c : code O O1)
    {Dacc Te Ty BVar : Type}
    (Rs : m_state MC -> greadings Dacc Te Ty (El El_o El_o1 smp_c) BVar)
    (coercion : El El_o El_o1 smp_c -> m_comp MC (El El_o El_o1 co_c))
    (is_id : El El_o El_o1 co_c -> m_comp MC bool)
    (smp : El El_o El_o1 smp_c) (s0 : m_state MC) : Prop :=
  glater_ok St s0 smp (coercion smp)
    (gcoercion_is_id St smp_c co_c Rs is_id smp).

(* ======================================================================== *)
(* 3. What is proved of the two premises                                    *)
(* ======================================================================== *)

(* If every return of the typing of a simple from a state with [ok] that
   holds its inputs satisfies [gtype_simple_typed], then [gtype_simple_calls]
   holds at every anchor. *)
Definition gtype_simple_all_gives_calls_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC)
    (te_c mode_c ty_c smp_c : code O O1) (Dacc BVar : Type)
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c)
         (El El_o El_o1 smp_c) BVar)
    (mode_of : El El_o El_o1 mode_c -> FlambdaBindingTime.Name_mode.t)
    (type_simple :
       El El_o El_o1 te_c -> option (El El_o El_o1 mode_c) ->
       El El_o El_o1 smp_c ->
       m_comp MC (El El_o El_o1 ty_c * El El_o El_o1 smp_c)),
    (forall (te : El El_o El_o1 te_c) (mode : El El_o El_o1 mode_c)
       (smp : El El_o El_o1 smp_c),
       gif_returns_ok St (te, mode, smp) (type_simple te (Some mode) smp)
         (gtype_simple_typed te_c ty_c smp_c Rs (mode_of mode) te smp)) ->
    forall (te : El El_o El_o1 te_c) (mode : El El_o El_o1 mode_c)
      (smp : El El_o El_o1 smp_c) (s0 : m_state MC),
      gtype_simple_calls O El_o O1 El_o1 MC St te_c mode_c ty_c smp_c Rs
        mode_of type_simple te mode smp s0.

(* If, wherever [coercion] returns from a state with [ok] that holds the
   simple and gives it a reading, [is_id] on its answer returns only [true]
   from states with [ok] that hold that answer, [gcoercion_calls] holds. *)
Definition gcoercion_all_gives_calls_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (smp_c co_c : code O O1)
    (Dacc Te Ty BVar : Type)
    (Rs : m_state MC -> greadings Dacc Te Ty (El El_o El_o1 smp_c) BVar)
    (coercion : El El_o El_o1 smp_c -> m_comp MC (El El_o El_o1 co_c))
    (is_id : El El_o El_o1 co_c -> m_comp MC bool),
    (forall smp : El El_o El_o1 smp_c,
       gif_returns_ok St smp (coercion smp)
         (fun s co _ =>
            forall c_m : FlambdaIdentifiers.simple,
              r_simple (Rs s) smp = Some c_m ->
              gif_returns_ok St co (is_id co) (fun _ b _ => b = true))) ->
    forall (smp : El El_o El_o1 smp_c) (s0 : m_state MC),
      gcoercion_calls O El_o O1 El_o1 MC St smp_c co_c Rs coercion is_id
        smp s0.
