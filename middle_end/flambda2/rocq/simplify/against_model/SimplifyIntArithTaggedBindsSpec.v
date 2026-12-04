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


(* THE ARITHMETIC OF TAGGED IMMEDIATES GIVES THE [Let] WHAT ITS RULES
   TAKE: one statement of the whole function [simplify] of Simplify's
   [Binary_arith_like], at the integer operations of the tagged
   immediates ([Binary_int_arith_tagged_immediate.simplify]). It is the
   function of SimplifyIntArithTaggedSpec.v. THE CONCLUSION IS ANOTHER:
   not that the result reads as a decision that is right of a [Let]
   ([decision_correct]), but what the model's rules for a [Let] take
   ([result_binds], SimplifyResultBindsSpec.v), said of the RUNS of the
   operation:
   - the result is Invalid, and the operation has no value;
   - or the result has a term that reads as SOME term of the model,
     the operation runs as that term, and the accumulator of the
     result reads as SOME environment that follows the [Let]
     ([let_starts]: from a start under the environment given
     ([starts good]), where the operation has run in range to a value
     of the kind, a run starts under it with the variable of the
     result bound to the value).
   And the result does not ask for reification ([does_not_reify]: it
   is not rewritten, and it is Invalid or its flag is false).
   THE CONCLUSION DOES NOT SAY WHICH TERM AN OK RESULT HAS (a result
   with a term): of such a result [result_binds] says that its term
   reads as SOME term of the model. OF AN INVALID RESULT IT ASKS ONLY
   THAT THE OPERATION HAS NO VALUE ([never_runs]): nothing of the
   result is read, and its flag is not constrained. WHAT THE TEXT OF
   SIMPLIFY DOES, which the conclusion does not encode: the term
   is a constant, one of the two arguments, the negation or the
   complement of one of them, or the operation given.

   Under the readings and eleven groups of contracts: the five of
   SimplifyIntArithTaggedSpec.v; [texts] (SimplifyExprContractsSpec.v),
   [binding_texts] and [definitions] (SimplifyBindingSpec.v),
   [environments] (SimplifyTypingEnvContractsSpec.v), [result_flags]
   (SimplifyResultBindsSpec.v) and [alias_types], below. AND UNDER ALL
   THE PREMISES OF THE STATEMENT.

   ONE NEW CLAIM ([alias_types]): the alias type that Simplify makes of
   the other argument, where the operation is that argument, reads as
   the model's alias type at the kind of the values. IT IS ASSUMED, NOT
   PROVED, as the claims of SimplifyContractsSpec.v are. A file that
   its line of evidence names is under middle_end/flambda2/ of the tree
   of this commit. THE CLAIM IS A READING BY SYNTAX: it asks nothing of
   the kind of the simple, so it holds at a wrong kind too. The two
   premises on the kinds of the types of the arguments are what
   justify its use here.

   THE PREMISES OF SimplifyIntArithTaggedSpec.v THAT STAY. The inputs
   read as the model's; the 64-bit width; the numbers that the provers
   answer fit; the types of the two arguments are well formed
   ([well_formed_input], twice).
   THE PREMISES THAT CHANGE.
   - The type of each argument: [argument_typed]
     (FlambdaModelPrimitiveRunsSpec.v), which asks less than
     [argument_type]: the type may be that of a simple of which the
     argument is the canonical element.
   - THE TYPE OF EACH ARGUMENT IS OF THE KIND OF THE VALUES. It is
     needed where the operation is the other argument and Simplify
     gives the variable the alias type of that argument. The reading of
     the inputs does not give it. A caller has it from the check of the
     kinds of the arguments. (That the argument may occur in terms,
     which the binding needs there too, is no premise: in a well-formed
     environment it follows from [argument_typed], by the model's
     FlambdaModelArgumentInTermsSpec.v.)
   - NO PREMISE says that the environment is not bottom, and none
     reads the type of the variable of the result. The claim about
     [DA.add_variable] of SimplifyContractsSpec.v ([make_variable]) is
     not used. In its place is the theorem of the binding
     (SimplifyBindingSpec.v). Its premises that no claim gives are ONE
     PREMISE here, [binds_premises] (SimplifyResultBindsSpec.v): the
     variable of the result reads as the model's variable [x_m] at the
     normal mode; the environment is well formed, has not the variable
     at any mode, and fits; [binding_keeps], for every type that reads
     as a type that this function may give the variable
     ([arith_result_type]: the tagged immediates of a list, any tagged
     immediate, the alias type of one of the two arguments), and for no
     other; [good_valid] and [good_kept_by_binding], at the kind of
     the values.
   - THAT THE ENVIRONMENT FITS ([typing_env_fits]) IS SHOWN BY NO
     THEOREM HERE. A caller has to show it.
   - [binding_keeps] IS A NEST OF PREMISES ON WHAT THE CALLS RETURN,
     and not one trace of a run: what the equation of the variable
     answers keeps the environment that the definition answered.
     The like is known false of some equations
     (SimplifyTypingEnvContractsSpec.v, the head, 2); nothing false is
     known of an equation with such a type on a variable that the
     environment has not.

   THE TYPE OF THE VARIABLE IS NOT READ BACK from the accumulator of
   the result, and no environment of the model is named
   (SimplifyBindingSpec.v says why).

   NOT COVERED: a run on which a prover answers a number that does not
   fit (the two premises [answer_fits]).
   NOT SAID: that [simplify] returns (SimplifyIntArithTaggedSpec.v
   names the three places where the text asserts).
   NOT SAID: which type the variable has. The first statement
   (SimplifyIntArithTaggedSpec.v) reads the result as a decision, BY
   ITS CONSTRUCTOR: where the term stays or becomes another primitive,
   the decision has the type; where the result is Invalid or becomes a
   simple (a constant, an argument), no type is read. Here the start
   of the run is all that is said of the accumulator.
   NOT SAID: what the caller does with the result.
   The limits of every theorem over the contracts are in the head of
   SimplifyContractsSpec.v.

   REACH: SAYS NOTHING OF THE COMPILER AS STATED: it assumes
   [num_minus_one] of [numbers]; [make_constant_of_number] and
   [make_zero] of [makers], which cannot all hold of the compiler, with
   no condition on the reading (README.md, the section CLAIMS THAT DO
   NOT HOLD OF THE COMPILER).

   ON RUNS: reach not shown. By a count outside this tree (version 7 of
   the table of reach, row simplify_arith_tagged_binds), on runs of
   Simplify on the tree's test units the cited checker reports no
   failure among its selected checks on 1861 of the 1931 calls of the
   dispatcher on an arithmetic of tagged immediates that it checked (of
   1995; 1861 and 1931 as version 21 of the table of reach gives them,
   with the bound 33000 on the checker's work in a unit)
   ([binding_keeps] in part, and for the type that the function gave
   only). On the others the environment does not read as one of the
   model's. It does not check what is asked of the term given,
   [good_valid] nor [good_kept_by_binding].

   The proof is in SimplifyIntArithTaggedBindsProofs.v. This file
   follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc Flambda
  Flambda2_types Flambda_kind Flambda_primitive Name Simple
  Simplify_primitive_result Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypingEnv FlambdaTypingEnvInvariantSpec
  FlambdaMeetSpec.
From OxCamlFlambda2Types Require FlambdaProversSpec.
From SimplifyPortAgainstModel Require Export SimplifyResultBindsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The alias type of the other argument                                  *)
(* ======================================================================== *)

(* The kind of the results of the arithmetic of tagged immediates, as
   the text has it: what [K.Standard_int_or_float.to_kind] gives for
   the tagged immediates. *)
Definition kind_of_tagged_results : K.t :=
  SimplifyPort.Simplify_binary_primitive.K_Standard_int_or_float_to_kind
    K.Standard_int_or_float.Tagged_immediate.

Record alias_types (R : readings) : Prop := {
  (* [T.alias_type_of], at that kind, of a simple that reads: the type
     returned reads as the model's alias type, at the kind of the
     values, of what the simple reads as. *)
  (* ASSUMED. Read: types/grammar/type_grammar.ml 4314 to 4316 (at the
     kind of the values, the type that equals the simple);
     kinds/flambda_kind.ml 1327 to 1329 (the kind of the tagged
     immediates is that of the values). The model:
     rocq/types/grammar/FlambdaTypeGrammar.v, [alias_type_of].
     Tested, on 27 November 2026, outside this tree: on 34 simples (20
     variables, a symbol, 9 tagged immediates, null, and 3 simples of
     other kinds): none fails; the control (the alias type at the kind
     of the naked immediates) fails on 34 of 34. The simple and the
     type were read as the model's by
     tests/semantics/types/type_converter.ml.
     THE CLAIM ASKS NOTHING OF THE KIND OF THE SIMPLE, and it holds of
     a simple of another kind too. That the argument is of the kind of
     the values is a premise of the statement. *)
  alias_of_tagged :
    forall (s : Simple.t) (s_m : simple),
      simple_reads R s s_m ->
      if_returns (T.alias_type_of kind_of_tagged_results s)
        (fun ty => type_reads R ty (alias_type_of Value s_m))
}.

(* ======================================================================== *)
(* 2. The types that the function may give the variable                     *)
(* ======================================================================== *)

(* On a result that is not Invalid: the type of the tagged immediates
   of a list; the type of any tagged immediate; the alias type of one
   of the two arguments. *)
Definition arith_result_type (arg1_m arg2_m : simple) (ty_m : flambda_type)
    : Prop :=
  (exists l : list Z, ty_m = these_tagged_immediates l)
  \/ ty_m = any_tagged_immediate
  \/ ty_m = alias_type_of Value arg1_m
  \/ ty_m = alias_type_of Value arg2_m.

(* ======================================================================== *)
(* 3. The statement                                                         *)
(* ======================================================================== *)

(* [term] is the term that Simplify is given, [x] the variable of the
   result, which reads as [x_m]. The model's term is the operation [op]
   on what the two arguments read as. [good] and [good'] are the
   properties of the valuation before and after the [Let]
   (FlambdaModelExitsSpec.v). FOR THE 64-BIT WIDTH ONLY: the premise
   [width_is_64]. *)
Definition simplify_arith_tagged_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option name)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    numbers R -> sets R -> lists -> makers R -> provers R ->
    texts X -> binding_texts X -> definitions R name_of var_of kind_of ->
    environments R name_of subkind_of -> result_flags -> alias_types R ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (op : P.binary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (dbg : Debuginfo.t) (arg1 : Simple.t) (arg1_ty : T.t)
      (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (arg1_m : simple) (ty1_m : flambda_type)
      (arg2_m : simple) (ty2_m : flambda_type) (x_m : variable),
      inputs_read R dacc term arg1 arg1_ty arg2 arg2_ty tenv
        (arith op arg1_m arg2_m) arg1_m ty1_m arg2_m ty2_m ->
      width_is_64 dacc ->
      answer_fits R dacc arg1_ty ->
      answer_fits R dacc arg2_ty ->
      argument_typed tenv arg1_m ty1_m ->
      argument_typed tenv arg2_m ty2_m ->
      FlambdaTypeGrammar.kind ty1_m = Value ->
      FlambdaTypeGrammar.kind ty2_m = Value ->
      FlambdaProversSpec.well_formed_input tenv ty1_m ->
      FlambdaProversSpec.well_formed_input tenv ty2_m ->
      binds_premises R X var_of good good' dacc x tenv x_m
        (arith op arg1_m arg2_m) Value (arith_result_type arg1_m arg2_m) ->
      if_returns
        (Tagged_arith.simplify op dacc term dbg arg1 arg1_ty arg2 arg2_ty x)
        (fun r : SPR.t =>
           result_binds good good' R x_m Value tenv
             (arith op arg1_m arg2_m) r
           /\ does_not_reify r).
