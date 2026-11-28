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


(* A STORE TO A FIELD OF A BLOCK GIVES THE [Let] WHAT ITS RULES TAKE:
   one statement of the whole function [simplify_block_set] of
   Simplify (Simplify_binary_primitive.v).

   REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE
   STATED COVERAGE AND CONDITIONS: it assumes [equation_terms] of
   [environments] (coverage and conditions: the input environment, which
   fits, with its one variable in its own cache, the name and the type
   of the equation, and a faithful reading of the modes of the
   environment answered), which fails as specified in its entry
   (README.md, the section CLAIMS THAT DO NOT HOLD OF THE COMPILER). A
   reading outside an entry's coverage and conditions is not classified
   by that entry; another entry may still apply.

   ON RUNS: reach not shown. No run of Simplify on a term is recorded in
   which the premises of the statement hold together. What there is:
   a closed model-side instance in which the premises of the Ok-result's
   semantic obligation hold together (SimplifyBlockAccessWitnessSpec.v),
   which shows that they are consistent and is not reach; and one run of
   the function through its dispatcher, on a state that a test built by
   hand, in which its premises were not checked (THE WITNESS, below).

   WHAT THE TEXT OF SIMPLIFY DOES. It looks at nothing: the result has
   the term given, and the variable gets the type of the tagged
   immediate 0, which is how the compiler writes the unit value.

   THE CONCLUSION is what the model's rules for a [Let] take, said of
   the RUNS of the model's store ([block_set],
   FlambdaModelBlockSetRunsSpec.v), in the form of
   SimplifyMutableBlockLoadSpec.v: the result is Invalid and the store
   has no value; or the result has a term that reads as SOME term of
   the model, the store runs as that term, and the accumulator of the
   result reads as SOME environment that follows the [Let]
   ([let_starts]: from a start under the environment given, where the
   store has run in range to a value of the kind of the values, a run
   starts under it with the variable of the result bound to the
   value). And the result does not ask for reification
   ([does_not_reify]). IT IS [result_binds_as]
   (SimplifyBlockAccessContractsSpec.v) AND NOT [result_binds], as
   there: the term of an Ok result (a result with a term) is read by
   [block_result_term_reads], the reading of a load OR of a store.
   THE CONCLUSION SAYS NO MORE OF THAT TERM than that it reads so as
   SOME term of the model that the store given runs as. IT DOES NOT
   SAY WHICH TERM AN OK RESULT HAS, NOR THAT THE RESULT IS NOT
   INVALID. What the text does, which is a step of the proof and is
   not concluded: the result is Ok and has the term given, which
   reads as the store given and runs as itself. The text makes no
   result that is Invalid.

   THE HEAP. A store changes the heap. [runs_as] is of the value, of
   THE HEAP AFTER and of the record: where the store given runs, the
   term of the result runs to the same value, the same heap after and
   the same record. That heap is the one AFTER THE STORE GIVEN, not
   the heap as it came. [let_starts] is of a start after a run to any
   heap after: a start does not speak of the heap. SO THE THEOREM HAS
   NO FORMULA OF THE HEAP AFTER A STORE: it says that the two terms
   leave the same heap, and not which. (The witness shows the heap
   after one store.) A STORE HAS A VALUE ONLY ON A LOCATION WHOSE
   CELL IS A BLOCK MADE [Mutable] (the comment before
   [FlambdaHeapSpec.exec_heap_primitive]); where it has none, the two
   obligations on the run and on the start are empty.

   Under the readings (those of the interface, and [block_readings])
   and five groups of contracts: [texts]
   (SimplifyExprContractsSpec.v), [binding_texts] and [definitions]
   (SimplifyBindingSpec.v), [environments]
   (SimplifyTypingEnvContractsSpec.v); and [block_access]
   (SimplifyBlockAccessContractsSpec.v), OF WHICH THREE FIELDS ARE
   USED: [type_this_tagged_zero], [named_of_term] and
   [text_create_unit]. THE CLAIMS OF THE INTERFACE ABOUT THE DECLARED
   [SPR.create] ARE NOT USED: the declared [SPR.create_unit] runs as
   its text, and the proof steps through the text of [create]. AND
   UNDER ALL THE PREMISES OF THE STATEMENT.

   THE PREMISES.
   - [block_set_inputs_read]: the accumulator reads as [tenv], and the
     term given is a store that reads as the model's store [d], with
     some debugging information ([block_set_reads]: an access kind of
     values; a mark that reads; two simples that read).
   - NO PREMISE on the two arguments that the function is given, nor
     on their types, nor on the access kind, the mark and the field
     that it is given: the function looks at none of them.
   - [binds_premises] (SimplifyResultBindsSpec.v), at the kind of the
     values and for ONE type that the variable may get, the type of
     the tagged immediate 0. THAT THE ENVIRONMENT FITS
     ([typing_env_fits]) IS SHOWN BY NO THEOREM HERE. A caller has to
     show it. [binding_keeps] is a nest of premises on what the calls
     return, and not one trace of a run.

   NOT COVERED: a store into a block of floats or into a mixed block
   (the model has neither), and a store whose mark does not read: the
   term does not read, and the statement says nothing of it.

   THE WITNESS. On the model's side, a closed instance in which the
   premises of what is concluded of an Ok result hold together: a
   start, a state that satisfies the environment strictly, a run in
   range of a store to unit (SimplifyBlockAccessWitnessSpec.v,
   [store_runs_from_a_start]). On the side of the calls, ONE RUN OF
   THE COMPILER'S FUNCTION, on 27 November 2026, outside this tree,
   through the dispatcher of the binary primitives, ON AN ACCUMULATOR
   THAT THE TEST BUILT BY HAND and not one that Simplify came to on a
   term, of the assignment of the
   constant tagged immediate 9 to field 0 of a variable of the kind
   of the values: the result is Ok, its term is the term given, its
   flag is false, and the type that its accumulator has for the
   variable of the result reads as the model's type of the tagged
   immediate 0. A RUN SHOWS ONE STATE: it does not show a premise
   that is of every state ([binding_keeps]), and the premises of the
   statement were not checked in that run.

   NOT SAID: that [simplify_block_set] returns; what the caller does
   with the result. The limits of every theorem over the contracts are
   in the head of SimplifyContractsSpec.v. No premise is on the
   machine width.

   The proof is in SimplifyBlockSetProofs.v. This file follows no file
   of the compiler. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc Flambda
  Flambda2_types Flambda_kind Flambda_primitive Name Simple
  Simplified_named Simplify_primitive_result Target_ocaml_int Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPortAgainstModel Require Export
  SimplifyBlockAccessContractsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* The inputs of the function read as the model's: the accumulator as
   [tenv], and the term given is a store that reads as [d], with some
   debugging information. *)
Definition block_set_inputs_read (R : readings) (B : block_readings)
    (dacc : DA.t) (term : Named.t) (tenv : Typing_env.t) (d : named)
    : Prop :=
  accumulator_reads R dacc tenv
  /\ exists (prim : P.t) (dbg0 : Debuginfo.t),
       term = SimplifyPort.decl.Flambda.Prim prim dbg0
       /\ block_set_reads R B prim d.

(* The one type that the function may give the variable: the type of
   the tagged immediate 0. *)
Definition unit_type (ty_m : flambda_type) : Prop :=
  ty_m = this_tagged_immediate 0.

(* [term] is the term that Simplify is given, which reads as the
   model's store [d]; [x] is the variable of the result, which reads
   as [x_m]. The other arguments are those that the function does not
   look at. [good] and [good'] are the properties of the valuation
   before and after the [Let] (FlambdaModelExitsSpec.v). *)
Definition simplify_block_set_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings) (B : block_readings)
    (name_of : SimplifyPort.decl.Name.t -> option name)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    texts X -> binding_texts X -> definitions R name_of var_of kind_of ->
    environments R name_of subkind_of -> block_access R ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (access_kind : P.Block_access_kind.t) (init : P.Init_or_assign.t)
      (field : SimplifyPort.decl.Target_ocaml_int.t) (dacc : DA.t)
      (term : Named.t) (dbg : Debuginfo.t) (arg1 : Simple.t)
      (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (d : named) (x_m : variable),
      block_set_inputs_read R B dacc term tenv d ->
      binds_premises R X var_of good good' dacc x tenv x_m d Value
        unit_type ->
      if_returns
        (SimplifyPort.Simplify_binary_primitive.simplify_block_set
           access_kind init field dacc term dbg arg1 arg1_ty arg2 arg2_ty x)
        (fun r : SPR.t =>
           result_binds_as (block_result_term_reads R B) good good' R x_m
             Value tenv d r
           /\ does_not_reify r).
