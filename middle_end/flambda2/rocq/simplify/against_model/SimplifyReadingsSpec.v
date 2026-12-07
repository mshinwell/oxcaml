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


(* The readings: how values of the Rocq text of Simplify are related to
   values of the model. Many theorems of this folder about the functions of
   Simplify use them. README.md explains the terms reading, contract, model
   and Rocq text of Simplify. The contracts are in SimplifyContractsSpec.v,
   and what makes a decision right is in SimplifyOutcomeSpec.v.

   The record [readings] gives what Rocq cannot define, since the
   compiler's numbers, sets, simples, types, typing environments and
   accumulators are declared names without a text. Six of its fields are
   functions, which relate a value to one thing at most; [fits] is a
   predicate and [env_reads] a relation. From the record, the file defines
   the readings of a primitive, of a term, of the inputs of a binary
   primitive, and of a result of Simplify as a decision. It also defines
   [width_is_64] and [answer_fits], two premises on the run that many
   statements about arithmetic take. A theorem takes the readings of its
   inputs as a premise. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaKind
  FlambdaPrimitive.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaSimplifyPassSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive.
From Simplify.decl Require Bound_var Downwards_acc Downwards_env
  Flambda Flambda2_types Flambda_kind Flambda_primitive Number_adjuncts
  Or_invalid Simple Simplified_named Simplify_primitive_result
  Target_system.
From SimplifyAgainstModel Require FlambdaModelIntArithOtherPrimitiveSpec.
From SimplifyAgainstModel Require Export
  FlambdaPortIntArithOtherSideResultSpec SimplifyOutcomeSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* 1. What is given                                                         *)
(* ======================================================================== *)

Record readings : Type := {
  (* A number of the compiler, as an integer. *)
  value_of : Num.t -> Z;
  (* The numbers that fit the machine, for which the contracts about
     arithmetic are stated. It is meant to hold of the numbers of 64-bit
     width. *)
  fits : Num.t -> Prop;
  (* A set of numbers, as the list of its contents in the order of its
     fold. *)
  contents_of : Num.Set_.t -> list Num.t;
  (* The same, for a set of pairs of numbers. *)
  pair_contents_of : Num.Pair.Set_.t -> list (Num.t * Num.t);
  (* The reading of a simple: a simple of the model, if it has one. *)
  simple_of : Simple.t -> option FlambdaIdentifiers.simple;
  (* The reading of a type: a type of the model, if it has one. *)
  type_of : T.t -> option FlambdaTypeGrammar.flambda_type;
  (* The readings of a typing environment. It is a relation because the
     tests of the model replay an environment instead of converting it. It
     is meant to relate an environment that is bottom only to environments
     of the model that are bottom. The contracts of
     SimplifyTypingEnvContractsSpec.v do not say whether it tells apart code
     age relations or the scopes of levels. *)
  env_reads : T.Typing_env.t -> FlambdaTypingEnv.Typing_env.t -> Prop;
  (* The type that an accumulator gives a variable, if it gives one. *)
  type_of_variable : DA.t -> Bound_var.t -> option T.t
}.

Definition simple_reads (R : readings) (s : Simple.t)
    (s_m : FlambdaIdentifiers.simple) : Prop :=
  simple_of R s = Some s_m.

Definition type_reads (R : readings) (ty : T.t)
    (ty_m : FlambdaTypeGrammar.flambda_type) : Prop :=
  type_of R ty = Some ty_m.

(* ======================================================================== *)
(* 2. What is defined: the inputs                                           *)
(* ======================================================================== *)

(* The model's term of the arithmetic [op] of two tagged immediates. *)
Definition arith (op : P.binary_int_arith_op)
    (arg1_m arg2_m : FlambdaIdentifiers.simple) : FlambdaTermLanguage.named :=
  FlambdaTermLanguage.Prim
    (Model.Binary
       (Model.Int_arith FlambdaKind.Standard_tagged_immediate
          (int_arith_op_of_port op)))
    [arg1_m; arg2_m].

(* The reading of a primitive as a term of the model. Only the arithmetic
   of two tagged immediates and the bitwise complement of one
   ([complement_of], FlambdaModelIntArithOtherPrimitiveSpec.v) have one,
   when their arguments have readings. If the first argument of a
   subtraction has the reading [Const (Tagged_immediate 0)] and the second
   the reading [arg_m], the reading is [negation_of arg_m]. *)
Definition primitive_reads (R : readings) (prim : P.t)
    (d : FlambdaTermLanguage.named) : Prop :=
  match prim with
  | P.Binary (P.Int_arith_ K.Standard_int.Tagged_immediate op) arg1 arg2 =>
    exists arg1_m arg2_m : FlambdaIdentifiers.simple,
      simple_reads R arg1 arg1_m
      /\ simple_reads R arg2 arg2_m
      /\ d = arith op arg1_m arg2_m
  | P.Unary (P.Int_arith K.Standard_int.Tagged_immediate P.Not) arg =>
    exists arg_m : FlambdaIdentifiers.simple,
      simple_reads R arg arg_m
      /\ d = FlambdaModelIntArithOtherPrimitiveSpec.complement_of arg_m
  | _ => False
  end.

(* The reading of a term: that of a simple, or that of a primitive. The
   debugging information of a primitive plays no part. *)
Definition term_reads (R : readings) (term : Named.t)
    (d : FlambdaTermLanguage.named) : Prop :=
  match term with
  | Simplify.decl.Flambda.Simple s =>
    exists s_m : FlambdaIdentifiers.simple,
      simple_reads R s s_m /\ d = FlambdaTermLanguage.Simple s_m
  | Simplify.decl.Flambda.Prim prim _ => primitive_reads R prim d
  | Simplify.decl.Flambda.Set_of_closures _ _
  | Simplify.decl.Flambda.Static_consts _
  | Simplify.decl.Flambda.Rec_info _ =>
    False
  end.

(* [tenv] is a reading of the accumulator: if the calls that fetch the
   typing environment of [dacc] return, that environment has [tenv] as a
   reading. Simplify asks its provers in that environment. *)
Definition accumulator_reads (R : readings) (dacc : DA.t)
    (tenv : FlambdaTypingEnv.Typing_env.t) : Prop :=
  if_returns (DA.denv dacc)
    (fun denv =>
       if_returns (DE.typing_env denv) (fun te => env_reads R te tenv)).

(* The machine width of the environment of [dacc] is 64 bits, if the calls
   that fetch it return. It is not a contract. The model's tagged immediates
   are those of a 64-bit target (D17, middle_end/flambda2/rocq/DECISIONS.md).
   *)
Definition width_is_64 (dacc : DA.t) : Prop :=
  if_returns (DA.denv dacc)
    (fun denv =>
       if_returns (DE.machine_width denv)
         (fun w => w = Target_system.Machine_width.mk_Sixty_four)).

(* If the calls that fetch the typing environment of [dacc] return and the
   prover of tagged immediates, asked of that environment and of [ty],
   returns a set of numbers, every number of the set satisfies [fits]. It is
   not a contract. No statement of this folder gives this premise of a run
   of the compiler. *)
Definition answer_fits (R : readings) (dacc : DA.t) (ty : T.t) : Prop :=
  if_returns (DA.denv dacc)
    (fun denv =>
       if_returns (DE.typing_env denv)
         (fun te =>
            if_returns
              (Simplify.decl.Number_adjuncts.For_tagged_immediates
                 .unboxed_prover te ty)
              (fun answer =>
                 forall nums : Num.Set_.t,
                   answer = T.Known_result nums ->
                   forall c : Num.t,
                     In c (contents_of R nums) -> fits R c))).

(* The inputs of a function of Simplify on a binary primitive have
   readings: [tenv] of the accumulator, [arg1_m], [ty1_m], [arg2_m] and
   [ty2_m] of the two arguments and their types, and [d] of the term given
   to Simplify. *)
Definition inputs_read (R : readings) (dacc : DA.t) (term : Named.t)
    (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
    (tenv : FlambdaTypingEnv.Typing_env.t) (d : FlambdaTermLanguage.named)
    (arg1_m : FlambdaIdentifiers.simple)
    (ty1_m : FlambdaTypeGrammar.flambda_type)
    (arg2_m : FlambdaIdentifiers.simple)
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

(* The reading of a result [r] of Simplify on a primitive as a decision
   [a]. [term] is the term given to Simplify, and [x] the result variable.
   - If [r] is Invalid, [a] is [Becomes_invalid].
   - If its term is a simple, [a] is [Becomes_simple] of the simple's
     reading.
   - If its term is a primitive, the accumulator of [r] gives [x] a type
     with a reading [ty_m], and [a] may be [Stays_with_type ty_m] if the
     primitive and its debugging information are those of [term]. It may be
     [Becomes_primitive d' ty_m] if the primitive has a reading [d']. Both
     readings are possible when both conditions hold.
   No other result has a reading. *)
Definition result_reads (R : readings) (term : Named.t) (x : Bound_var.t)
    (r : SPR.t) (a : decision) : Prop :=
  match r with
  | Simplify.decl.Simplified_named.Rewritten _ => False
  | Simplify.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | Simplify.decl.Or_invalid.Invalid =>
      a = Decides FlambdaSimplifyPassSpec.Becomes_invalid
    | Simplify.decl.Or_invalid.Ok sn =>
      match Simplify.decl.Simplified_named.named sn with
      | Simplify.decl.Simplified_named.Simple s =>
        exists s_m : FlambdaIdentifiers.simple,
          simple_reads R s s_m
          /\ a = Decides (FlambdaSimplifyPassSpec.Becomes_simple s_m)
      | Simplify.decl.Simplified_named.Prim prim dbg =>
        exists (ty : T.t) (ty_m : FlambdaTypeGrammar.flambda_type),
          type_of_variable R (SPR.dacc simplified) x = Some ty
          /\ type_reads R ty ty_m
          /\ ((term = Simplify.decl.Flambda.Prim prim dbg
               /\ a = Decides (FlambdaSimplifyPassSpec.Stays_with_type ty_m))
              \/ exists d' : FlambdaTermLanguage.named,
                   primitive_reads R prim d'
                   /\ a = Becomes_primitive d' ty_m)
      | Simplify.decl.Simplified_named.Set_of_closures _ _
      | Simplify.decl.Simplified_named.Rec_info _ =>
        False
      end
    end
  end.
