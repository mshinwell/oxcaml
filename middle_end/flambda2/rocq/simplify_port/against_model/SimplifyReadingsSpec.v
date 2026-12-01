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


(* THE READINGS: how a value of Simplify is read as a value of the model.
   Fixed once, for every theorem of this folder that says that a function
   of Simplify is right. The claims about the compiler are in
   SimplifyContractsSpec.v; what is right of a rewrite, in
   SimplifyOutcomeSpec.v.

   1. THE RECORD [readings] holds what Rocq cannot define: the compiler's
      numbers, sets, simples, types, typing environments and accumulators
      are declared names here, without a text.
   2. DEFINED from it, by the constructors that Rocq has: the reading of
      a primitive, of a term, of the inputs of a binary primitive, and of
      A RESULT of Simplify as a decision.

   A READING THAT SAYS NOTHING. Seven of the eight fields are FUNCTIONS:
   a function relates a value to one thing at most, never to everything.
   Each field says below what follows if it reads nothing. [env_reads]
   is the one RELATION. A theorem has the reading of its inputs as a
   premise: THAT INPUTS WHICH READ EXIST IS SHOWN NOWHERE HERE. The
   functions that the tests of the model use to convert a value of the
   compiler are what is meant; Rocq does not say so.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel
  FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaSimplifyPassSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
From SimplifyPort.decl Require Bound_var Downwards_acc Downwards_env
  Flambda Flambda2_types Flambda_kind Flambda_primitive Number_adjuncts
  Or_invalid Simple Simplified_named Simplify_primitive_result
  Target_system.
From SimplifyPortAgainstModel Require FlambdaModelIntArithOtherPrimitiveSpec.
From SimplifyPortAgainstModel Require Export
  FlambdaPortIntArithOtherSideResultSpec SimplifyOutcomeSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* 1. What is given                                                         *)
(* ======================================================================== *)

Record readings : Type := {
  (* A number of the compiler, as an integer. A constant function makes
     the claim of [Num.equal] false of the compiler. *)
  value_of : Num.t -> Z;
  (* The numbers that fit the machine: the claims of the arithmetic are
     for them. MEANT: the number has the 64-bit width; nothing proves
     that [fits] is that test. If none fits, the claim of [Num.zero]
     says that it never returns; if all fit, the claim of [Num.equal]
     says that it stops on no two numbers, which is false of two
     widths. *)
  fits : Num.t -> Prop;
  (* A set of numbers as its finite contents, in the order of its fold.
     If every set reads as empty, the claims of the provers say that no
     number is possible where a set is known. *)
  contents_of : Num.Set_.t -> list Num.t;
  (* The same for a set of pairs of numbers. If every set reads as
     empty, the claim of [Num.cross_product] is false. *)
  pair_contents_of : Num.Pair.Set_.t -> list (Num.t * Num.t);
  (* A simple, as the simple of the model that it reads as, if it reads.
     If no simple reads, no theorem has inputs that read. *)
  simple_of : Simple.t -> option FlambdaModel.simple;
  (* A type, as the type of the model that it reads as, if it reads. If
     no type reads, no theorem has inputs that read. *)
  type_of : T.t -> option FlambdaTypeGrammar.flambda_type;
  (* A typing environment reads as an environment of the model. A
     RELATION: the tests of the model replay an environment, they do not
     convert it. If it relates nothing, no theorem has inputs that read;
     if it relates every two, the claims of the provers say of every
     environment of the model what a prover answered in one, which is
     false. MEANT: the reading keeps the bottom flag (an environment of
     the compiler that is bottom reads only as an environment of the
     model that is bottom); the replay of the tests alone may not keep
     it. *)
  env_reads : T.Typing_env.t -> FlambdaTypingEnv.Typing_env.t -> Prop;
  (* The type that an accumulator has for a variable, if it has one. If
     it never has one, the claim of [DA.add_variable] is false. *)
  type_of_variable : DA.t -> Bound_var.t -> option T.t
}.

Definition simple_reads (R : readings) (s : Simple.t)
    (s_m : FlambdaModel.simple) : Prop :=
  simple_of R s = Some s_m.

Definition type_reads (R : readings) (ty : T.t)
    (ty_m : FlambdaTypeGrammar.flambda_type) : Prop :=
  type_of R ty = Some ty_m.

(* ======================================================================== *)
(* 2. What is defined: the inputs                                           *)
(* ======================================================================== *)

(* The model's term of the arithmetic of tagged immediates. *)
Definition arith (op : P.binary_int_arith_op)
    (arg1_m arg2_m : FlambdaModel.simple) : FlambdaModel.named :=
  FlambdaModel.Prim
    (Model.Binary
       (Model.Int_arith FlambdaKindModel.Standard_tagged_immediate
          (int_arith_op_of_port op)))
    [arg1_m; arg2_m].

(* A primitive of the compiler reads as a term of the model. TWO
   PRIMITIVES READ SO FAR: the arithmetic of two tagged immediates, and
   the bitwise complement of one, which is the model's [complement_of]
   (FlambdaModelIntArithOtherPrimitiveSpec.v). No other primitive reads.
   The subtraction of an argument from a simple that reads as the
   constant 0 so reads as the model's [negation_of] the argument: by
   their definitions, [arith P.Sub (Const (Tagged_immediate 0)) arg_m]
   is [negation_of arg_m]. *)
Definition primitive_reads (R : readings) (prim : P.t)
    (d : FlambdaModel.named) : Prop :=
  match prim with
  | P.Binary (P.Int_arith_ K.Standard_int.Tagged_immediate op) arg1 arg2 =>
    exists arg1_m arg2_m : FlambdaModel.simple,
      simple_reads R arg1 arg1_m
      /\ simple_reads R arg2 arg2_m
      /\ d = arith op arg1_m arg2_m
  | P.Unary (P.Int_arith K.Standard_int.Tagged_immediate P.Not) arg =>
    exists arg_m : FlambdaModel.simple,
      simple_reads R arg arg_m
      /\ d = FlambdaModelIntArithOtherPrimitiveSpec.complement_of arg_m
  | _ => False
  end.

(* A term reads as a term of the model: a simple, or a primitive that
   reads. The debugging information of a primitive is not read. *)
Definition term_reads (R : readings) (term : Named.t)
    (d : FlambdaModel.named) : Prop :=
  match term with
  | SimplifyPort.decl.Flambda.Simple s =>
    exists s_m : FlambdaModel.simple,
      simple_reads R s s_m /\ d = FlambdaModel.Simple s_m
  | SimplifyPort.decl.Flambda.Prim prim _ => primitive_reads R prim d
  | SimplifyPort.decl.Flambda.Set_of_closures _ _
  | SimplifyPort.decl.Flambda.Static_consts _
  | SimplifyPort.decl.Flambda.Rec_info _ =>
    False
  end.

(* The accumulator reads as [tenv]: on every run, the typing environment
   of its environment reads as [tenv]. It is the environment in which
   Simplify asks the provers on a run that starts from [dacc]. *)
Definition accumulator_reads (R : readings) (dacc : DA.t)
    (tenv : FlambdaTypingEnv.Typing_env.t) : Prop :=
  if_returns (DA.denv dacc)
    (fun denv =>
       if_returns (DE.typing_env denv) (fun te => env_reads R te tenv)).

(* THE WIDTH OF THE MACHINE, for a run that starts from [dacc]: the
   machine width of the accumulator's environment is the 64-bit one. A
   PREMISE of each statement about arithmetic, and no contract: it is
   false of a 32-bit build, of which such a statement then says nothing.
   The model's tagged immediates are those of a 64-bit target (its
   decision D17, which is open). *)
Definition width_is_64 (dacc : DA.t) : Prop :=
  if_returns (DA.denv dacc)
    (fun denv =>
       if_returns (DE.machine_width denv)
         (fun w => w = Target_system.Machine_width.mk_Sixty_four)).

(* THE NUMBERS THAT THE PROVER ANSWERS FIT, for a run that starts from
   [dacc] and for a type [ty]: where the prover of the tagged
   immediates, asked of the typing environment of the accumulator's
   environment and of [ty], returns a set of numbers, every number of
   the set fits. A PREMISE of each statement about arithmetic, for the
   type of each argument, and no contract. It is the invariant that the
   numbers in the types of an environment have the width of the
   machine, which nothing here checks. IT IS NOT A CLAIM OF EVERY
   ENVIRONMENT AND TYPE: a type that holds numbers of another width
   reads too, and nothing was read that says that the prover leaves
   such numbers out. *)
Definition answer_fits (R : readings) (dacc : DA.t) (ty : T.t) : Prop :=
  if_returns (DA.denv dacc)
    (fun denv =>
       if_returns (DE.typing_env denv)
         (fun te =>
            if_returns
              (SimplifyPort.decl.Number_adjuncts.For_tagged_immediates
                 .unboxed_prover te ty)
              (fun answer =>
                 forall nums : Num.Set_.t,
                   answer = T.Known_result nums ->
                   forall c : Num.t,
                     In c (contents_of R nums) -> fits R c))).

(* The inputs of a function of Simplify on a binary primitive read as
   the model's: the accumulator as [tenv]; the two arguments and their
   two types; and the term that Simplify is given, as the term [d] of
   which the theorem speaks. *)
Definition inputs_read (R : readings) (dacc : DA.t) (term : Named.t)
    (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
    (tenv : FlambdaTypingEnv.Typing_env.t) (d : FlambdaModel.named)
    (arg1_m : FlambdaModel.simple)
    (ty1_m : FlambdaTypeGrammar.flambda_type)
    (arg2_m : FlambdaModel.simple)
    (ty2_m : FlambdaTypeGrammar.flambda_type) : Prop :=
  accumulator_reads R dacc tenv
  /\ simple_reads R arg1 arg1_m
  /\ type_reads R arg1_ty ty1_m
  /\ simple_reads R arg2 arg2_m
  /\ type_reads R arg2_ty ty2_m
  /\ term_reads R term d.

(* ======================================================================== *)
(* 3. What is defined: a result                                             *)
(* ======================================================================== *)

(* A result of Simplify on a primitive reads as a decision. [term] is
   the term that Simplify was given, and [x] the variable of the result.
   - Its field is Invalid: [Becomes_invalid].
   - Its term is a simple: [Becomes_simple] of what the simple reads as.
   - Its term is a primitive, and the accumulator of the result has for
     [x] a type that reads as [ty_m]. If the primitive is the one of
     [term], with its debugging information: [Stays_with_type ty_m]. If
     the primitive reads as [d']: [Becomes_primitive d' ty_m]. (A
     primitive that is the one of [term] and reads has both readings;
     of the second, [decision_correct] asks what it asks of the first,
     and that a term refines itself.)
   NO RESULT READS AS [Not_known] OR AS [Stays_with_kind], and a result
   that is rewritten, a set of closures or [Rec_info] has no reading.
   WHERE THE TERM BECOMES A SIMPLE, THE TYPE THAT THE ACCUMULATOR GETS
   FOR [x] IS NOT READ, and the field [try_reify] of a result is never
   read. *)
Definition result_reads (R : readings) (term : Named.t) (x : Bound_var.t)
    (r : SPR.t) (a : decision) : Prop :=
  match r with
  | SimplifyPort.decl.Simplified_named.Rewritten _ => False
  | SimplifyPort.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | SimplifyPort.decl.Or_invalid.Invalid =>
      a = Decides FlambdaSimplifyPassSpec.Becomes_invalid
    | SimplifyPort.decl.Or_invalid.Ok sn =>
      match SimplifyPort.decl.Simplified_named.named sn with
      | SimplifyPort.decl.Simplified_named.Simple s =>
        exists s_m : FlambdaModel.simple,
          simple_reads R s s_m
          /\ a = Decides (FlambdaSimplifyPassSpec.Becomes_simple s_m)
      | SimplifyPort.decl.Simplified_named.Prim prim dbg =>
        exists (ty : T.t) (ty_m : FlambdaTypeGrammar.flambda_type),
          type_of_variable R (SPR.dacc simplified) x = Some ty
          /\ type_reads R ty ty_m
          /\ ((term = SimplifyPort.decl.Flambda.Prim prim dbg
               /\ a = Decides (FlambdaSimplifyPassSpec.Stays_with_type ty_m))
              \/ exists d' : FlambdaModel.named,
                   primitive_reads R prim d'
                   /\ a = Becomes_primitive d' ty_m)
      | SimplifyPort.decl.Simplified_named.Set_of_closures _ _
      | SimplifyPort.decl.Simplified_named.Rec_info _ =>
        False
      end
    end
  end.
