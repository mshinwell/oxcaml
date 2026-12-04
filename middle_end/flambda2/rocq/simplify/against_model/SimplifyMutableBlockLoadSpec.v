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


(* A LOAD MARKED MUTABLE GIVES THE [Let] WHAT ITS RULES TAKE: one
   statement of the whole function [simplify_mutable_block_load] of
   Simplify (Simplify_unary_primitive.v), and one statement that says
   how its conclusion stands to [result_binds].

   REACH OF [simplify_mutable_load_binds]: SAYS NOTHING OF THE COMPILER
   UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: it
   assumes [equation_terms] of [environments] (coverage and conditions:
   the input environment, which fits, with its one variable in its own
   cache, the name and the type of the equation, and a faithful reading
   of the modes of the environment answered), which fails as specified
   in its entry (README.md, the section CLAIMS THAT DO NOT HOLD OF THE
   COMPILER). A reading outside an entry's coverage and conditions is
   not classified by that entry; another entry may still apply.

   ON RUNS: reach not shown. No run of Simplify on a term is recorded in
   which the premises of the first statement hold together. What there
   is: a closed model-side instance in which the premises of the
   Ok-result's semantic obligation hold together
   (SimplifyBlockAccessWitnessSpec.v), which shows that they are
   consistent and is not reach; and two runs of the function through its
   dispatcher, on states that a test built by hand, in which its
   premises were not checked (THE WITNESS, below).

   WHAT THE TEXT OF SIMPLIFY DOES. It asks whether the argument is a
   constant. If it is, the result is Invalid. If not, the result has
   the term given, and the variable gets the unknown type of the kind
   of the result of the primitive.

   THE CONCLUSION is what the model's rules for a [Let] take, said of
   the RUNS of the model's load ([block_load],
   FlambdaModelBlockLoadRunsSpec.v):
   - the result is Invalid, and the load has no value ([never_runs]);
   - or the result has a term that reads as SOME term of the model,
     the load runs as that term, and the accumulator of the result
     reads as SOME environment that follows the [Let] ([let_starts]:
     from a start under the environment given, where the load has run
     in range to a value of the kind of the values, a run starts under
     it with the variable of the result bound to the value).
   And the result does not ask for reification ([does_not_reify]).
   IT IS [result_binds_as] (SimplifyBlockAccessContractsSpec.v) AND
   NOT [result_binds]: the term of an Ok result (a result with a term)
   is read by [block_result_term_reads], the reading of a load OR of a
   store, which [result_term_reads] of SimplifyResultBindsSpec.v
   cannot read. THE CONCLUSION SAYS NO MORE OF THAT TERM than that it
   reads so as SOME term of the model that the load given runs as.
   THE SECOND STATEMENT says that [result_binds] is [result_binds_as]
   at [result_term_reads]: the two differ in the reading of that term
   and in nothing else.
   THE CONCLUSION DOES NOT SAY WHICH TERM AN OK RESULT HAS, NOR WHEN
   THE RESULT IS INVALID. What the text does, which is a step of the
   proof and is not concluded: an Ok result has the term given, which
   reads as the load given and runs as itself.

   THE HEAP. The load reads a cell of the heap where its argument is
   a location, and it changes no heap. [never_runs], [runs_as] and
   [let_starts] are of every heap and of the heap after: nothing here
   is special to a primitive that reads the heap. THE THEOREM SAYS
   NOTHING OF THE VALUE THAT IS LOADED but its kind: the type that the
   variable gets is the unknown type of the kind of the values.

   Under the readings (those of the interface, and [block_readings]
   for the access kind and the field) and six groups of contracts:
   [makers] (SimplifyContractsSpec.v), OF WHICH ONE FIELD IS USED,
   [make_invalid]; [texts] (SimplifyExprContractsSpec.v),
   [binding_texts] and [definitions] (SimplifyBindingSpec.v),
   [environments] (SimplifyTypingEnvContractsSpec.v); and
   [block_access] (SimplifyBlockAccessContractsSpec.v), OF WHICH FIVE
   FIELDS ARE USED: [constant_is_constant], [result_kind_of_load],
   [type_unknown], [named_of_term] and [text_create_unknown]. THE
   CLAIMS OF THE INTERFACE ABOUT THE DECLARED [SPR.create] ARE NOT
   USED: the declared [SPR.create_unknown] runs as its text, and the
   proof steps through the text of [create]. AND UNDER ALL THE
   PREMISES OF THE STATEMENT.

   THE PREMISES.
   - [block_load_inputs_read]: the accumulator reads as [tenv]; the
     argument reads as [arg_m]; the primitive given is a load, with
     any mark, with an access kind of values that reads as [kind_m],
     a field that reads as [field_m] and an argument that reads as
     [arg_m]; the term given is that primitive with some debugging
     information. THE MARK OF THE LOAD IS NOT ASKED TO BE [Mutable]:
     the function does not look at it, and what is concluded is right
     of a load with any mark. Simplify calls the function for a load
     marked [Mutable] only.
   - NO PREMISE on the type of the argument: the function does not
     look at it.
   - [binds_premises] (SimplifyResultBindsSpec.v), at the kind of the
     values and for ONE type that the variable may get, the unknown
     type of that kind. THAT THE ENVIRONMENT FITS ([typing_env_fits])
     IS SHOWN BY NO THEOREM HERE. A caller has to show it.
     [binding_keeps] is a nest of premises on what the calls return,
     and not one trace of a run.

   NOT COVERED: a load whose access kind is of a block of floats or of
   a mixed block (the model has neither): its term does not read, and
   the statement says nothing of it.

   THE WITNESS. On the model's side, a closed instance in which the
   premises of what is concluded of an Ok result hold together: a
   start, a state that satisfies the environment strictly, a run in
   range of a load to a value of the kind
   (SimplifyBlockAccessWitnessSpec.v, [load_runs_from_a_start]). On
   the side of the calls, TWO RUNS OF THE COMPILER'S FUNCTION, on 27
   November 2026, outside this tree, through the dispatcher of the
   unary primitives, ON AN ACCUMULATOR THAT THE TEST BUILT BY HAND and
   not one that Simplify came to on a term, of a load marked [Mutable]
   of field 0: on the constant
   tagged immediate 5 the result is Invalid; on a variable of the
   kind of the values the result is Ok, its term is the term given,
   its flag is false, and the type that its accumulator has for the
   variable of the result reads as the model's unknown type of the
   kind of the values. A RUN SHOWS ONE STATE: it does not show a
   premise that is of every state ([binding_keeps]), and the premises
   of the statement were not checked in those runs.

   NOT SAID: that [simplify_mutable_block_load] returns; what the
   caller does with the result. The limits of every theorem over the
   contracts are in the head of SimplifyContractsSpec.v. No premise is
   on the machine width.

   The proofs are in SimplifyMutableBlockLoadProofs.v. This file
   follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc Flambda
  Flambda2_types Flambda_kind Flambda_primitive Mutability Name Simple
  Simplified_named Simplify_primitive_result Target_ocaml_int Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSubkindSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPortAgainstModel Require Export
  SimplifyBlockAccessContractsSpec.
Import ListNotations.

(* The inputs of the function read as the model's: the accumulator as
   [tenv]; the argument as [arg_m]; the primitive given is a load,
   with any mark [mut], whose access kind reads as [kind_m], whose
   field reads as [field_m] and whose argument reads as [arg_m]; the
   term given is that primitive, with some debugging information. *)
Definition block_load_inputs_read (R : readings) (B : block_readings)
    (dacc : DA.t) (term : Named.t) (original_prim : P.t) (arg : Simple.t)
    (tenv : Typing_env.t)
    (kind_m : FlambdaPrimitiveModel.block_access_kind)
    (mut : SimplifyPort.decl.Mutability.t) (field_m : Z) (arg_m : simple)
    : Prop :=
  accumulator_reads R dacc tenv
  /\ simple_reads R arg arg_m
  /\ exists (kind : P.Block_access_kind.t)
       (field : SimplifyPort.decl.Target_ocaml_int.t) (a : Simple.t)
       (dbg0 : Debuginfo.t),
       original_prim = P.Unary (P.Block_load kind mut field) a
       /\ term = SimplifyPort.decl.Flambda.Prim original_prim dbg0
       /\ access_kind_of_compiler B kind = Some kind_m
       /\ int_of B field = field_m
       /\ simple_reads R a arg_m.

(* The one type that the function may give the variable: the unknown
   type of the kind of the values. *)
Definition unknown_value (ty_m : flambda_type) : Prop :=
  ty_m = unknown Value.

(* [term] is the term that Simplify is given and [original_prim] its
   primitive; [x] is the variable of the result, which reads as [x_m].
   The model's term is the load of the field [field_m] of what the
   argument reads as. [access_kind] and [field] are the two arguments
   that the function does not look at. [good] and [good'] are the
   properties of the valuation before and after the [Let]
   (FlambdaModelExitsSpec.v). *)
Definition simplify_mutable_load_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings) (B : block_readings)
    (name_of : SimplifyPort.decl.Name.t -> option name)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    makers R -> texts X -> binding_texts X ->
    definitions R name_of var_of kind_of ->
    environments R name_of subkind_of -> block_access R ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (access_kind : P.Block_access_kind.t)
      (field : SimplifyPort.decl.Target_ocaml_int.t) (original_prim : P.t)
      (dacc : DA.t) (term : Named.t) (dbg : Debuginfo.t) (arg : Simple.t)
      (arg_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t)
      (kind_m : FlambdaPrimitiveModel.block_access_kind)
      (mut : SimplifyPort.decl.Mutability.t) (field_m : Z) (arg_m : simple)
      (x_m : variable),
      let d :=
        block_load kind_m (mutability_of_compiler mut) field_m arg_m
      in
      block_load_inputs_read R B dacc term original_prim arg tenv kind_m
        mut field_m arg_m ->
      binds_premises R X var_of good good' dacc x tenv x_m d Value
        unknown_value ->
      if_returns
        (SimplifyPort.Simplify_unary_primitive.simplify_mutable_block_load
           access_kind field original_prim dacc term dbg arg arg_ty x)
        (fun r : SPR.t =>
           result_binds_as (block_result_term_reads R B) good good' R x_m
             Value tenv d r
           /\ does_not_reify r).

(* [result_binds] is [result_binds_as] at the reading of a term that
   it has ([result_term_reads]). *)
Definition result_binds_as_itself_statement : Prop :=
  forall (good good' : Typing_env.t -> static_env -> env -> Prop)
    (R : readings) (x_m : variable) (kind : flambda_kind)
    (tenv : Typing_env.t) (d : named) (r : SPR.t),
    result_binds good good' R x_m kind tenv d r
    <-> result_binds_as (result_term_reads R) good good' R x_m kind tenv d
          r.
