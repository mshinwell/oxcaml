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


(* THE READINGS OF A GROUP OVER A MACHINE, WITH ITS TYPES AS
   PARAMETERS. A toy machine cannot make a value of a declared
   type that it was not given, so a group whose Example must have calls
   that return takes the types of its values as parameters, and with
   them the readings of those values ([greadings]: of a simple, a type,
   a typing environment, the type of a variable of an accumulator, an
   accumulator). OF SIMPLIFY'S ROCQ TEXT the types are the declared ones and the
   readings those of SimplifyReadingsSpec.v, BY DEFINITION
   ([port_readings]): no equality is assumed.

   This file follows no file of the compiler. *)

From OxCamlFlambda2 Require FlambdaModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Bound_var Downwards_acc Flambda2_types
  Simple.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  SimplifyReadingsSpec.

Record greadings (Dacc Te Ty Smp BVar : Type) : Type := {
  r_simple : Smp -> option FlambdaModel.simple;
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

(* THE READINGS OF SIMPLIFY'S ROCQ TEXT: the declared types, the readings of the
   folder. *)
Definition port_readings (R : readings)
    : greadings SimplifyPort.decl.Downwards_acc.t
        SimplifyPort.decl.Flambda2_types.Typing_env.t
        SimplifyPort.decl.Flambda2_types.t SimplifyPort.decl.Simple.t
        SimplifyPort.decl.Bound_var.t :=
  {| r_simple := simple_of R;
     r_type := type_of R;
     r_env := env_reads R;
     r_type_of_variable := type_of_variable R;
     r_accumulator := accumulator_reads R |}.
