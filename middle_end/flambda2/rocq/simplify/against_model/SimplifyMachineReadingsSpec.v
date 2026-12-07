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


(* The readings of a group of contracts over a machine. README.md explains
   the terms reading, contract, machine and Rocq text of Simplify. A toy
   machine cannot make a value of a declared type that it was not given, so
   a group whose Example needs calls that return takes the types of its
   values as parameters, with their readings. [greadings] holds readings of
   a simple, a type, a typing environment, the type that an accumulator has
   for a variable, and an accumulator.

   For the declared types of the Rocq text of Simplify, [port_readings R]
   takes four fields from [R] and uses [accumulator_reads R] from
   SimplifyReadingsSpec.v for the accumulator.

   This file follows no file of the compiler. *)

From OxCamlFlambda2 Require FlambdaTermLanguage.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Bound_var Downwards_acc Flambda2_types
  Simple.
From SimplifyAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  SimplifyReadingsSpec.

Record greadings (Dacc Te Ty Smp BVar : Type) : Type := {
  r_simple : Smp -> option FlambdaIdentifiers.simple;
  r_type : Ty -> option OxCamlFlambda2Types.FlambdaTypeGrammar.flambda_type;
  r_env : Te -> OxCamlFlambda2Types.FlambdaTypingEnv.Typing_env.t -> Prop;
  r_type_of_variable : Dacc -> BVar -> option Ty;
  r_accumulator :
    Dacc -> OxCamlFlambda2Types.FlambdaTypingEnv.Typing_env.t -> Prop
}.

Arguments r_simple {Dacc Te Ty Smp BVar} _ _.
Arguments r_type {Dacc Te Ty Smp BVar} _ _.
Arguments r_env {Dacc Te Ty Smp BVar} _ _ _.
Arguments r_type_of_variable {Dacc Te Ty Smp BVar} _ _ _.
Arguments r_accumulator {Dacc Te Ty Smp BVar} _ _ _.

(* The readings that [R] gives, at the declared types. *)
Definition port_readings (R : readings)
    : greadings Simplify.decl.Downwards_acc.t
        Simplify.decl.Flambda2_types.Typing_env.t
        Simplify.decl.Flambda2_types.t Simplify.decl.Simple.t
        Simplify.decl.Bound_var.t :=
  {| r_simple := simple_of R;
     r_type := type_of R;
     r_env := env_reads R;
     r_type_of_variable := type_of_variable R;
     r_accumulator := accumulator_reads R |}.
