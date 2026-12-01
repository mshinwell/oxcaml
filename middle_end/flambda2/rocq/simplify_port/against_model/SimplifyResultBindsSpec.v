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


(* WHAT A RESULT OF SIMPLIFY ON A PRIMITIVE GIVES THE [Let] THAT BINDS
   ITS VARIABLE: definitions, and one group of two claims about the
   compiler ([result_flags], on the flag of the results that two
   functions of the compiler return). No statement is here. The
   theorems that conclude what is defined here take their premises on
   the binding in one form, [binds_premises], which is here too.

   The model's rules for a [Let] (FlambdaModelExitsSpec.v) speak of
   RUNS of the defining expression [d]. [decision_correct] of
   SimplifyOutcomeSpec.v speaks of [Let]s, and the model has no rule
   from the second to the first. So a result is read here once more,
   as what the rules take:
   - the result is Invalid, and [d] has no value ([never_runs]): the
     [Let] goes wrong ([let_wrong]);
   - or the result has a term that reads as some [d'], [d] runs as
     [d'] ([runs_as]: the [Let] is rebuilt with [d'], [named_as]), and
     the accumulator of the result reads as SOME environment under
     which a run starts once [d] has run, with the variable bound
     ([let_starts]).
   A RESULT THAT IS [Rewritten] IS REJECTED: [result_binds] is [False]
   of it. It is not a case that is left uncovered.
   THE FLAG [try_reify] OF A RESULT IS NOT IN [result_binds]: a result
   gives the [Let] the same with either value of it. What the flag
   changes is what [simplify_named] does next with a result that has a
   term. [does_not_reify] IS A CONDITION ON THE RESULT, AND NO MORE: it
   is not rewritten, and it is Invalid or its flag is false, so that
   it asks for no reification. WHAT [simplify_named] THEN DOES WITH THE
   RESULT IS NOT SAID HERE: a file of definitions proves nothing of
   it. The group [result_flags] says which flag two makers of results
   give A RESULT THAT IS [Simplified]; the claims of the other files on
   those makers do not speak of the flag. THE TWO FIELDS ALONE DO NOT
   EXCLUDE A [Rewritten] RESULT: of one they say nothing (their case
   for it is [True]). A proof has that from the claims of the other
   files on the two makers.
   A CLAIM OF THE GROUP IS ASSUMED, NOT PROVED, as in
   SimplifyContractsSpec.v. Each has a comment that begins ASSUMED,
   with the lines of the compiler that were read. A file that it names
   is under middle_end/flambda2/ of the tree of this commit.
   THE TYPE OF THE VARIABLE IS NOT READ BACK from the accumulator, and
   NO ENVIRONMENT OF THE MODEL IS NAMED: SimplifyBindingSpec.v says why
   and how the start is shown.
   [let_starts] IS OF A RUN IN RANGE TO A VALUE OF THE KIND, FROM A
   START: its three premises are in FlambdaModelExitsSpec.v. [runs_as]
   and [never_runs] are of every state that satisfies the environment
   strictly (FlambdaModelPrimitiveRunsSpec.v).

   THE TERM OF A RESULT ([result_term_reads]). A simple reads as the
   model's. A primitive reads in one of four ways, and no merged
   reading is made of them:
   - as the interface reads it ([primitive_reads],
     SimplifyReadingsSpec.v);
   - as one of the three binary primitives that the theorems cover, on
     two simples that read: the arithmetic and the comparison of tagged
     immediates, and physical equality ([binary_primitive_reads]);
   - as a unary primitive of SimplifyUnaryContractsSpec.v
     ([unary_primitive_reads]);
   - as a unary primitive of SimplifyUnaryKindsContractsSpec.v
     ([kinds_primitive_reads]).
   No other term of a result reads.

   No REACH line: definitions and one group of two claims about the
   compiler ([result_flags]), each assumed; no statement is here, and
   so nothing is proved here about a run of Simplify. This file
   follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Bound_var Downwards_acc Flambda2_types
  Flambda_kind Flambda_primitive Or_invalid Simple Simplified_named
  Simplify_primitive_result.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaSimplifyPassSpec.
From SimplifyPortAgainstModel Require Export SimplifyBindingSpec
  SimplifyIntCompContractsSpec SimplifyPhysEqualContractsSpec
  SimplifyUnaryKindsContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The term of a result                                                  *)
(* ======================================================================== *)

(* The three binary primitives that the theorems cover, as the
   model's. *)
Definition binary_primitive_reads (prim : P.binary_primitive)
    : option FlambdaPrimitiveModel.binary_primitive :=
  match prim with
  | P.Int_arith_ K.Standard_int.Tagged_immediate op =>
    Some
      (FlambdaPrimitiveModel.Int_arith Standard_tagged_immediate
         (int_arith_op_of_port op))
  | P.Int_comp K.Standard_int.Tagged_immediate behaviour =>
    Some
      (FlambdaPrimitiveModel.Int_comp Standard_tagged_immediate
         (model_behaviour behaviour))
  | P.Phys_equal test =>
    Some (FlambdaPrimitiveModel.Phys_equal (equality_of_compiler test))
  | _ => None
  end.

(* The model's term of a binary primitive on two simples. *)
Definition binary_term (prim_m : FlambdaPrimitiveModel.binary_primitive)
    (arg1_m arg2_m : simple) : named :=
  Prim (FlambdaPrimitiveModel.Binary prim_m) [arg1_m; arg2_m].

(* The term of a result reads as the model's term [d']. *)
Definition result_term_reads (R : readings)
    (term : SimplifyPort.decl.Simplified_named.simplified_named)
    (d' : named) : Prop :=
  match term with
  | SimplifyPort.decl.Simplified_named.Simple s =>
    exists s_m : simple, simple_reads R s s_m /\ d' = FlambdaModel.Simple s_m
  | SimplifyPort.decl.Simplified_named.Prim prim _ =>
    primitive_reads R prim d'
    \/ (exists (binary : P.binary_primitive) (arg1 arg2 : Simple.t)
         (prim_m : FlambdaPrimitiveModel.binary_primitive)
         (arg1_m arg2_m : simple),
         prim = P.Binary binary arg1 arg2
         /\ binary_primitive_reads binary = Some prim_m
         /\ simple_reads R arg1 arg1_m
         /\ simple_reads R arg2 arg2_m
         /\ d' = binary_term prim_m arg1_m arg2_m)
    \/ unary_primitive_reads R prim d'
    \/ kinds_primitive_reads R prim d'
  | SimplifyPort.decl.Simplified_named.Set_of_closures _ _
  | SimplifyPort.decl.Simplified_named.Rec_info _ =>
    False
  end.

(* ======================================================================== *)
(* 2. What a result gives the [Let]                                         *)
(* ======================================================================== *)

(* [d] is the defining expression of the [Let], [x_m] its variable and
   [kind] its kind; [tenv] is the environment where the [Let] is;
   [good] and [good'] are the properties of the valuation before and
   after it (FlambdaModelExitsSpec.v). A RESULT THAT IS REWRITTEN IS
   REJECTED: the definition is [False] of it, so no theorem that
   concludes it holds of such a result. It is not a case that is left
   uncovered. *)
Definition result_binds
    (good good' : Typing_env.t -> static_env -> env -> Prop) (R : readings)
    (x_m : variable) (kind : flambda_kind) (tenv : Typing_env.t) (d : named)
    (r : SPR.t) : Prop :=
  match r with
  | SimplifyPort.decl.Simplified_named.Rewritten _ => False
  | SimplifyPort.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | SimplifyPort.decl.Or_invalid.Invalid => never_runs tenv d
    | SimplifyPort.decl.Or_invalid.Ok sn =>
      exists (d' : named) (tenv' : Typing_env.t),
        result_term_reads R (SimplifyPort.decl.Simplified_named.named sn) d'
        /\ runs_as tenv d d'
        /\ accumulator_reads R (SPR.dacc simplified) tenv'
        /\ let_starts good good' tenv x_m kind d tenv'
    end
  end.

(* The result does not ask for reification: it is not rewritten, and
   it is Invalid or its flag [try_reify] is false. A CONDITION ON THE
   CONSTRUCTOR AND ON THE FLAG, and no more: of an Invalid result the
   flag is not constrained, and what [simplify_named] then does with
   the result is not said here. *)
Definition does_not_reify (r : SPR.t) : Prop :=
  match r with
  | SimplifyPort.decl.Simplified_named.Rewritten _ => False
  | SimplifyPort.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | SimplifyPort.decl.Or_invalid.Invalid => True
    | SimplifyPort.decl.Or_invalid.Ok _ => SPR.try_reify simplified = false
    end
  end.

(* ======================================================================== *)
(* 3. The flag of the results that two makers return                        *)
(* ======================================================================== *)

Record result_flags : Prop := {
  (* [SPR.create]: where the result returned is [Simplified], its flag
     is the flag given. OF A [Rewritten] RESULT THE FIELD SAYS NOTHING
     (that case is [True]): it does not exclude one. *)
  (* ASSUMED. Read: simplify/simplify_primitive_result.ml 27 to 33.
     Tested, on 27 November 2026, outside this tree: [SPR.create] on
     90 cases (3 accumulators, 15 terms, the two flags): none fails,
     and no result is rewritten; the control (the other flag) fails on
     90 of 90. Nothing is read as the model's: the field of the
     compiler's record is compared with the flag. *)
  flag_of_create :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns (SPR.create term try_reify dacc)
        (fun r =>
           match r with
           | SimplifyPort.decl.Simplified_named.Simplified simplified =>
             SPR.try_reify simplified = try_reify
           | SimplifyPort.decl.Simplified_named.Rewritten _ => True
           end);
  (* [SPR.create_unknown]: where the result returned is [Simplified],
     its flag is false. Of a [Rewritten] result the field says nothing,
     as the field before this one. *)
  (* ASSUMED. Read: simplify/simplify_primitive_result.ml 51 to 54, with
     27 to 33. Tested, on the same day and in the same way:
     [SPR.create_unknown] on 270 cases (the same accumulators and
     terms, a fresh variable of each of 6 kinds): none fails. *)
  flag_of_create_unknown :
    forall (dacc : DA.t) (x : Bound_var.t) (kind : K.t) (term : Named.t),
      if_returns (SPR.create_unknown dacc x kind term)
        (fun r =>
           match r with
           | SimplifyPort.decl.Simplified_named.Simplified simplified =>
             SPR.try_reify simplified = false
           | SimplifyPort.decl.Simplified_named.Rewritten _ => True
           end)
}.

(* ======================================================================== *)
(* 4. The premises on the binding, in one form                              *)
(* ======================================================================== *)

(* THE PREMISES OF THE THEOREM OF THE BINDING THAT NO CLAIM GIVES
   ([add_variable_starts], SimplifyBindingSpec.v), for a theorem that
   concludes [result_binds]. [x] is the variable of the result, which
   reads as [x_m]; [d] is the defining expression and [kind_m] the kind
   of its values; [may_give] says which types of the model the function
   may give the variable.
   - The variable reads at the normal mode, and the environment has it
     at no mode.
   - The environment is well formed and fits. THAT IT FITS
     ([typing_env_fits]) IS SHOWN BY NO THEOREM HERE: a caller has to
     show it.
   - [binding_keeps], FOR EVERY TYPE THAT READS AS ONE THAT THE FUNCTION
     MAY GIVE, AND FOR NO OTHER. It is a nest of premises on what the
     calls of the text of [DA.add_variable] return, and not one trace
     of a run (SimplifyBindingSpec.v).
   - [good_valid], and [good_kept_by_binding] at the kind. The second
     gives [good'] only, of a valuation that is given. *)
Definition binds_premises (R : readings) (X : expr_readings)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (good good' : Typing_env.t -> static_env -> env -> Prop) (dacc : DA.t)
    (x : Bound_var.t) (tenv : Typing_env.t) (x_m : variable) (d : named)
    (kind_m : flambda_kind) (may_give : flambda_type -> Prop) : Prop :=
  bound_variable_reads var_of x x_m
  /\ Typing_env.mem None tenv (Name_var x_m) = false
  /\ typing_env_well_formed tenv = true
  /\ typing_env_fits tenv
  /\ (forall (ty : T.t) (ty_m : flambda_type),
        type_reads R ty ty_m ->
        may_give ty_m ->
        binding_keeps R X dacc x ty)
  /\ good_valid good
  /\ good_kept_by_binding good good' tenv x_m kind_m d.

(* The types of the naked immediates of a list: what the comparison of
   tagged immediates and physical equality may give the variable. *)
Definition naked_immediates_of_a_list (ty_m : flambda_type) : Prop :=
  exists l : list Z, ty_m = these_naked_immediates l.
