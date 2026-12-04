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

(* FIVE DEFINITIONS ABOUT A RESULT OF [simplify_primitive] THAT ASKS
   FOR REIFICATION, AND NOTHING ELSE: no statement, no claim. They are
   in a file of their own so that the theorem about [simplify_named]
   at a primitive (SimplifyNamedPrimitiveBindsFullySpec.v) and the
   theorems about the primitives whose result has the flag
   [try_reify] true take the same definitions.

   - [kept_by_with_denv kept], [kept_by_every_map_denv kept]: the
     relation [kept] of the forms with more (SimplifyBindsFullySpec.v)
     holds from an accumulator to what [DA.with_denv] returns of it,
     whatever the environment, and to what [DA.map_denv] returns of
     it, whatever the function. TWO CLOSURES OF [kept] BESIDE THE
     THREE OF THAT FILE, for the calls on the accumulator that change
     its typing environment: its [kept_by_map_denv] is of the
     functions that keep the typing environment only.
   - [reify_calls prim x asks]: the declared calls that the text of
     [simplify_named] makes before [try_to_reify] (Simplify_named.v
     224 to 232), with what is asked of the kind and of the flag
     [allow_lifting] that [try_to_reify] is then given.
   - [reifies_by_keeping prim x r]: THE FIRST WAY. The result has a
     term, and the calls answer so that the theorem of
     SimplifyReifyKeepsSpec.v says that [try_to_reify] returns the
     term and the accumulator given. Nothing is asked of the model.
   - [reifies_by_equation ... r]: THE SECOND WAY. The result has a
     term, and what the theorem of SimplifyReifyBindsSpec.v takes
     holds AT ONE ENVIRONMENT [tenv1] that the accumulator of the
     result reads as, where reification may answer another simple or
     Invalid. It is said in the head of the definition.
   NEITHER WAY SAYS THAT THE FLAG IS TRUE: a statement that takes one
   asks it where the flag is true, or of a result that does not ask
   for reification ([does_not_reify], SimplifyResultBindsSpec.v).

   No REACH line: five definitions for the statements of other files,
   and no statement and no claim; nothing is proved or assumed here
   about a run of Simplify.

   This file follows no file of the compiler: it names declared
   functions of the Rocq text of Simplify, and writes out none. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Bound_var Downwards_acc Downwards_env
  Flambda_kind Flambda_primitive Name_mode Or_invalid Simplified_named
  Simplify_primitive_result Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaMeetSpec
  FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Export SimplifyBindsFullySpec
  SimplifyReifyBindsSpec FlambdaModelReifyRunsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. Two closures of [kept]                                                *)
(* ======================================================================== *)

(* [kept] holds from an accumulator to what [DA.with_denv] returns of
   it, WHATEVER THE ENVIRONMENT PUT IN. *)
Definition kept_by_with_denv (kept : DA.t -> DA.t -> Prop) : Prop :=
  forall (dacc : DA.t) (denv : SimplifyPort.decl.Downwards_env.t),
    if_returns (SimplifyPort.decl.Downwards_acc.with_denv dacc denv)
      (fun dacc' => kept dacc dacc').

(* [kept] holds from an accumulator to what [DA.map_denv] returns of
   it, WHATEVER THE FUNCTION. *)
Definition kept_by_every_map_denv (kept : DA.t -> DA.t -> Prop) : Prop :=
  forall (dacc : DA.t)
    (f : SimplifyPort.decl.Downwards_env.t ->
         M SimplifyPort.decl.Downwards_env.t),
    if_returns (SimplifyPort.decl.Downwards_acc.map_denv dacc f)
      (fun dacc' => kept dacc dacc').

(* ======================================================================== *)
(* 2. The calls before [try_to_reify]                                       *)
(* ======================================================================== *)

(* THE DECLARED CALLS THAT THE TEXT MAKES BEFORE [try_to_reify], in
   the order of the text, with what is asked ([asks]) of the kind and
   of the flag [allow_lifting] that [try_to_reify] is then given.
   Where [P.only_generative_effects] answers true of the primitive,
   the flag is what [Name_mode.is_normal] answers of the name mode of
   the variable; where it answers false, the flag is false and the
   name mode is not asked. The kind is what [P.result_kind'] answers
   of the primitive. Each [if_returns] is of one call, at every fuel
   and from every state. *)
Definition reify_calls (prim : P.t) (x : Bound_var.t)
    (asks : K.t -> bool -> Prop) : Prop :=
  if_returns (P.only_generative_effects prim)
    (fun generative =>
       (generative = true ->
        if_returns (SimplifyPort.decl.Bound_var.name_mode x)
          (fun mode =>
             if_returns (SimplifyPort.decl.Name_mode.is_normal mode)
               (fun normal =>
                  if_returns (P.result_kind' prim)
                    (fun kind_c => asks kind_c normal))))
       /\ (generative = false ->
           if_returns (P.result_kind' prim)
             (fun kind_c => asks kind_c false))).

(* ======================================================================== *)
(* 3. The two ways                                                          *)
(* ======================================================================== *)

(* THE FIRST WAY: THE PAIR IS KEPT. The result has a term, and the
   calls answer so that the theorem of SimplifyReifyKeepsSpec.v says
   that [try_to_reify] returns the term and the accumulator given
   ([reify_keeps], of the accumulator of the result). NOTHING IS
   ASKED OF THE MODEL, and the defining expression may be a primitive
   of the heap. *)
Definition reifies_by_keeping (prim : P.t) (x : Bound_var.t) (r : SPR.t)
    : Prop :=
  match r with
  | SimplifyPort.decl.Simplified_named.Rewritten _ => False
  | SimplifyPort.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | SimplifyPort.decl.Or_invalid.Invalid => False
    | SimplifyPort.decl.Or_invalid.Ok _ =>
      reify_calls prim x (reify_keeps (SPR.dacc simplified) x)
    end
  end.

(* THE SECOND WAY: REIFICATION MAY ANSWER ANOTHER SIMPLE, OR INVALID.
   [d] is the defining expression as the model has it, [x_m] its
   variable and [kind] its kind; [tenv] is the environment where the
   [Let] is. The result has a term, and:
   - [d] IS NO PRIMITIVE OF THE HEAP ([named_changes_heap],
     FlambdaHeapLawsSpec.v of the model; that test is conservative);
   - the property [good'] says what a property of a start has to say
     ([good_valid]);
   - the variable reads as [x_m] at the normal name mode;
   - THERE IS ONE ENVIRONMENT [tenv1] such that: the accumulator of
     the result reads as it; it follows the [Let] with a list of
     outer places kept, for every list that [tenv] knows
     ([let_starts_all]); the variable may occur in terms under it; it
     keeps [tenv] ([typing_env_kept], FlambdaMeetKeepsSpec.v of the
     model: it fits, and what fitted [tenv], was of a kind in it or
     was known to it is so in [tenv1]); what may occur in terms under
     [tenv] may under it ([terms_kept]); [good'] is kept by an
     equation of it that loses no valuation ([good_kept_by_equation],
     FlambdaModelReifyRunsSpec.v); and the calls answer what the
     theorem of SimplifyReifyBindsSpec.v asks ([reify_binds_asks]).
   THE ENVIRONMENT [tenv1] IS SAID AGAIN HERE: the form
   [result_binds_fully] has one under its own quantifier, and what
   reification needs is of the same one. *)
Definition reifies_by_equation (R : readings) (X : expr_readings)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (good good' : Typing_env.t -> static_env -> env -> Prop) (prim : P.t)
    (x : Bound_var.t) (x_m : variable) (kind : flambda_kind)
    (tenv : Typing_env.t) (d : named) (r : SPR.t) : Prop :=
  match r with
  | SimplifyPort.decl.Simplified_named.Rewritten _ => False
  | SimplifyPort.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | SimplifyPort.decl.Or_invalid.Invalid => False
    | SimplifyPort.decl.Or_invalid.Ok _ =>
      named_changes_heap d = false
      /\ good_valid good'
      /\ bound_variable_reads var_of x x_m
      /\ exists tenv1 : Typing_env.t,
           accumulator_reads R (SPR.dacc simplified) tenv1
           /\ let_starts_all good good' tenv x_m kind d tenv1
           /\ in_scope_in_terms tenv1 x_m
           /\ typing_env_kept tenv tenv1
           /\ terms_kept tenv tenv1
           /\ good_kept_by_equation good' tenv1
           /\ reify_calls prim x
                (reify_binds_asks R X (SPR.dacc simplified) x)
    end
  end.
