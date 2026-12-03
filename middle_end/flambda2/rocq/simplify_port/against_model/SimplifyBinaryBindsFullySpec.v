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


(* THE THEOREMS ABOUT THE BINARY PRIMITIVES THAT BIND THE VARIABLE OF
   A [Let], IN THE FORM WITH MORE (SimplifyBindsFullySpec.v): four
   statements, of three functions of Simplify and of their dispatcher.
   They are proved (SimplifyBinaryBindsFullyProofs.v).

   EACH IS A LANDED STATEMENT WITH ANOTHER CONCLUSION. The new
   statement, and the landed one that it is made from:
   - [arith_tagged_binds_fully_statement], from
     [simplify_arith_tagged_binds_statement] of
     SimplifyIntArithTaggedBindsSpec.v;
   - [comp_tagged_binds_fully_statement], from
     [simplify_comp_tagged_binds_statement] of
     SimplifyIntCompTaggedBindsSpec.v;
   - [phys_equal_binds_fully_statement], from
     [simplify_phys_equal_binds_statement] of
     SimplifyPhysEqualBindsSpec.v;
   - [binary_primitive_binds_fully_statement], from
     [binary_primitive_binds_statement] of
     SimplifyBinaryPrimitiveBindsSpec.v.
   THE READINGS, THE GROUPS OF CLAIMS AND THE PREMISES ARE THOSE OF
   THE LANDED STATEMENT, WORD FOR WORD, with three things more: the
   reading of the sets of names ([U]); ONE CLAIM, the group
   [result_names] of SimplifyBindsFullySpec.v; and ONE PREMISE,
   [kept_by_add_variable], on the relation [kept] that the statement
   is of. See the head of each landed file for its premises, for what
   was observed of them on test calls, and for what it does not cover
   and does not say.

   WHAT IS CONCLUDED is [result_binds_fully] in the place of
   [result_binds], at the reading of a term of
   SimplifyResultBindsSpec.v ([result_term_reads]), and that the result
   does not ask for reification, as before. So, more than the landed
   statement, of a result that is not Invalid: the free names of the
   term kept; the accumulator of the result keeps the accumulator
   given, under [kept]; and it reads as ONE environment that keeps
   the environment before ([typing_env_kept]), under which what may
   occur in terms under the environment before may occur in terms
   ([terms_kept]), and that follows the [Let] with a list of outer
   places kept, for every list that the environment before knows. THE
   FREE NAMES ARE SAID OF THE TERMS THAT THESE FUNCTIONS KEEP (the
   claim [result_names] is of those, and of no primitive with an
   allocation mode). AND LESS of the term: the two weaker forms of
   SimplifyNamedBindsAsSpec.v. THE LANDED STATEMENTS DO NOT FOLLOW
   FROM THESE, and these do not follow from them.

   WHICH STATEMENT TO TAKE. For what a result gives a [Let], take the
   statement of this file: it says of the accumulator of the result
   all that the landed one says, and more. Take the landed statement
   where the stronger form of the term is needed: that the defining
   expression never runs, or runs as the term kept ([never_runs],
   [runs_as], FlambdaModelPrimitiveRunsSpec.v).

   REACH OF [comp_tagged_binds_fully]: SAYS NOTHING OF THE COMPILER AS
   STATED: it assumes [make_constant_of_number] and [make_zero] of
   [makers]; [make_naked_constant] of [result_makers], which cannot all
   hold of the compiler, with no condition on the reading (README.md,
   the section CLAIMS THAT DO NOT HOLD OF THE COMPILER).

   REACH OF [phys_equal_binds_fully]: SAYS NOTHING OF THE COMPILER AS
   STATED: it assumes [make_constant_of_number] and [make_zero] of
   [makers]; [make_bool_constant] of [physical_equality], which cannot
   all hold of the compiler, with no condition on the reading
   (README.md, the section CLAIMS THAT DO NOT HOLD OF THE COMPILER).

   REACH OF [binary_primitive_binds_fully]: SAYS NOTHING OF THE COMPILER
   AS STATED: it assumes [make_constant_of_number] and [make_zero] of
   [makers]; [make_naked_constant] of [result_makers];
   [make_bool_constant] of [physical_equality]; [num_minus_one] of
   [numbers], which cannot all hold of the compiler, with no condition
   on the reading (README.md, the section CLAIMS THAT DO NOT HOLD OF THE
   COMPILER).

   REACH OF [arith_tagged_binds_fully]: SAYS NOTHING OF THE COMPILER AS
   STATED: it assumes [num_minus_one] of [numbers];
   [make_constant_of_number] and [make_zero] of [makers], which cannot
   all hold of the compiler, with no condition on the reading
   (README.md, the section CLAIMS THAT DO NOT HOLD OF THE COMPILER).

   ON RUNS: reach not shown. By counts outside this tree (version 10 of
   the table of reach, rows simplify_arith_tagged_binds,
   simplify_comp_tagged_binds, simplify_phys_equal_binds and
   binary_primitive_binds), on runs of Simplify on the tree's test
   units the cited checker reports no failure among its selected checks
   of the premises of the landed statements on 1861 of the 1931 checked
   calls of the arithmetic (of 1995), 541 of the 564 of the comparison
   (of 765; 541 and 564 as version 21 of the table of reach gives them,
   with the bound 33000 on the checker's work in a unit), 153 of the
   170 of physical equality (of 170) and 2536 of the 2650 of the
   dispatcher (of 2930; 2536 and 2650 as version 21 of the table of
   reach gives them, with the bound 33000 on the checker's work in a
   unit). Of the comparison, version 21 reports 541 of 564 checked
   calls with no failure among its selected checks. In each of two
   reported default-flag runs of version 25, with the same work bound,
   537 calls have no failure among its selected checks. The comparison
   of the two runs attributes the difference to four calls failing the
   added row-admissibility check L1, with no failure among the older
   checks.
   L1 requires recovery of a comparison to answer no primitive; it is a
   limit of the checker row, not a formal premise of the theorem of the
   comparison. At those four calls the checker's copy of recovery
   returns a primitive. These counts do not assert every premise of the
   theorem. It does not check [kept_by_add_variable], [good_valid] nor
   [good_kept_by_binding], nor, in the rows of the three primitives,
   what is asked of the term given. THREE PREMISES
   IT DECIDES IN PART ONLY. [binding_keeps]: in part, and for the
   type that the function gave only. In the row of the dispatcher,
   that the primitive given is [prim] on two simples that read as the
   arguments: it checks that the primitive given is a binary
   primitive and that its two simples read as the arguments, not that
   its operator is [prim]. And [recovers_nothing], which is of every
   run on which [recover_comparison_primitive] returns: it runs a
   copy of that function once, on the arguments of the call. It
   counts no claim of the groups that the statements take, and no
   call of the dispatcher on a primitive of another case.

   This file follows no file of the compiler: it names the functions
   of the Rocq text of Simplify, and writes out none of them. *)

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
From SimplifyPortAgainstModel Require Export SimplifyBinaryPrimitiveBindsSpec
  SimplifyBindsFullySpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The three functions                                                   *)
(* ======================================================================== *)

(* The arithmetic of tagged immediates: the statement of
   SimplifyIntArithTaggedBindsSpec.v, in the form with more. *)
Definition arith_tagged_binds_fully_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (U : up_readings)
    (name_of : SimplifyPort.decl.Name.t -> option name)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    numbers R -> sets R -> lists -> makers R -> provers R ->
    texts X -> binding_texts X -> definitions R name_of var_of kind_of ->
    environments R name_of subkind_of -> result_flags -> alias_types R ->
    result_names R U ->
    forall (kept : DA.t -> DA.t -> Prop)
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (op : P.binary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (dbg : Debuginfo.t) (arg1 : Simple.t) (arg1_ty : T.t)
      (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (arg1_m : simple) (ty1_m : flambda_type)
      (arg2_m : simple) (ty2_m : flambda_type) (x_m : variable),
      kept_by_add_variable kept ->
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
           result_binds_fully (result_term_reads R) U kept good good' R x_m
             Value tenv (arith op arg1_m arg2_m) dacc r
           /\ does_not_reify r).

(* The comparison of tagged immediates: the statement of
   SimplifyIntCompTaggedBindsSpec.v, in the form with more. *)
Definition comp_tagged_binds_fully_statement : Prop :=
  forall (R : readings) (Q : result_readings) (X : expr_readings)
    (U : up_readings)
    (name_of : SimplifyPort.decl.Name.t -> option name)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    sets R -> lists -> makers R -> provers R ->
    comparisons R -> results Q -> result_makers R Q ->
    texts X -> binding_texts X -> definitions R name_of var_of kind_of ->
    environments R name_of subkind_of -> result_flags ->
    result_names R U ->
    forall (kept : DA.t -> DA.t -> Prop)
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (behaviour : P.comparison_behaviour P.signed_or_unsigned)
      (dacc : DA.t) (term : Named.t) (dbg : Debuginfo.t)
      (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t)
      (arg2_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t)
      (arg1_m : simple) (ty1_m : flambda_type) (arg2_m : simple)
      (ty2_m : flambda_type) (x_m : variable),
      kept_by_add_variable kept ->
      int_comp_inputs_read R dacc term behaviour arg1 arg1_ty arg2
        arg2_ty tenv arg1_m ty1_m arg2_m ty2_m ->
      width_is_64 dacc ->
      answer_fits R dacc arg1_ty ->
      answer_fits R dacc arg2_ty ->
      argument_typed tenv arg1_m ty1_m ->
      argument_typed tenv arg2_m ty2_m ->
      FlambdaProversSpec.well_formed_input tenv ty1_m ->
      FlambdaProversSpec.well_formed_input tenv ty2_m ->
      binds_premises R X var_of good good' dacc x tenv x_m
        (comparison behaviour arg1_m arg2_m)
        (Naked_number Kind_naked_immediate) naked_immediates_of_a_list ->
      if_returns
        (Tagged_comp.simplify behaviour dacc term dbg arg1 arg1_ty arg2
           arg2_ty x)
        (fun r : SPR.t =>
           result_binds_fully (result_term_reads R) U kept good good' R x_m
             (Naked_number Kind_naked_immediate) tenv
             (comparison behaviour arg1_m arg2_m) dacc r
           /\ does_not_reify r).

(* Physical equality: the statement of SimplifyPhysEqualBindsSpec.v, in
   the form with more. *)
Definition phys_equal_binds_fully_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (U : up_readings)
    (name_of : SimplifyPort.decl.Name.t -> option name)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    makers R -> accumulator R -> physical_equality R -> unary_makers R ->
    texts X -> binding_texts X -> definitions R name_of var_of kind_of ->
    environments R name_of subkind_of -> result_flags ->
    result_names R U ->
    forall (kept : DA.t -> DA.t -> Prop)
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (op : P.equality_comparison) (dacc : DA.t) (term : Named.t)
      (dbg : Debuginfo.t) (arg1 : Simple.t) (arg1_ty : T.t)
      (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (arg1_m : simple) (ty1_m : flambda_type)
      (arg2_m : simple) (ty2_m : flambda_type) (x_m : variable),
      kept_by_add_variable kept ->
      phys_equal_inputs_read R dacc term op arg1 arg1_ty arg2 arg2_ty tenv
        arg1_m ty1_m arg2_m ty2_m ->
      argument_typed tenv arg1_m ty1_m ->
      argument_typed tenv arg2_m ty2_m ->
      FlambdaProversSpec.well_formed_input tenv ty1_m ->
      FlambdaProversSpec.well_formed_input tenv ty2_m ->
      ~ two_poisons_of_one_kind ty1_m ty2_m ->
      binds_premises R X var_of good good' dacc x tenv x_m
        (phys_equal op arg1_m arg2_m) (Naked_number Kind_naked_immediate)
        naked_immediates_of_a_list ->
      if_returns
        (SimplifyPort.Simplify_binary_primitive.simplify_phys_equal op dacc
           term dbg arg1 arg1_ty arg2 arg2_ty x)
        (fun r : SPR.t =>
           result_binds_fully (result_term_reads R) U kept good good' R x_m
             (Naked_number Kind_naked_immediate) tenv
             (phys_equal op arg1_m arg2_m) dacc r
           /\ does_not_reify r).

(* ======================================================================== *)
(* 2. The dispatcher                                                        *)
(* ======================================================================== *)

(* WHAT THE DISPATCHER'S RESULT SAYS, BY THE PRIMITIVE:
   [binary_binds_answer] of SimplifyBinaryPrimitiveBindsSpec.v, with
   the form with more in the three cases that have a theorem. [dacc]
   is the accumulator that the dispatcher is given. *)
Definition binary_binds_fully_answer (R : readings) (U : up_readings)
    (kept : DA.t -> DA.t -> Prop)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (prim : P.binary_primitive) (arg1_m arg2_m : simple) (x_m : variable)
    (tenv : Typing_env.t) (dacc : DA.t) (r : SPR.t) : Prop :=
  let binds (kind : flambda_kind) (d : named) :=
    result_binds_fully (result_term_reads R) U kept good good' R x_m kind
      tenv d dacc r
    /\ does_not_reify r
  in
  match prim with
  (* the arithmetic of tagged immediates *)
  | P.Int_arith_ K.Standard_int.Tagged_immediate op =>
    binds Value (arith op arg1_m arg2_m)
  (* the comparison of tagged immediates *)
  | P.Int_comp K.Standard_int.Tagged_immediate behaviour =>
    binds (Naked_number Kind_naked_immediate)
      (comparison behaviour arg1_m arg2_m)
  (* physical equality *)
  | P.Phys_equal test =>
    binds (Naked_number Kind_naked_immediate)
      (phys_equal test arg1_m arg2_m)
  (* not covered *)
  | P.Int_arith_ _ _ | P.Int_comp _ _ | P.Int_shift _ _
  | P.Array_load _ _ _ | P.String_or_bigstring_load _ _
  | P.Block_set _ _ _ =>
    binary_not_covered No_theorem_yet
  | P.Float_arith_ _ _ | P.Float_comp _ _ | P.Bigarray_load _ _ _
  | P.Bigarray_get_alignment _ | P.Atomic_load _ _ | P.Poke _
  | P.Read_offset _ _ =>
    binary_not_covered Not_in_the_model
  end.

(* The dispatcher: the statement of SimplifyBinaryPrimitiveBindsSpec.v,
   in the form with more. *)
Definition binary_primitive_binds_fully_statement : Prop :=
  forall (R : readings) (Q : result_readings) (X : expr_readings)
    (U : up_readings)
    (name_of : SimplifyPort.decl.Name.t -> option name)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    numbers R -> sets R -> lists -> makers R -> provers R ->
    comparisons R -> results Q -> result_makers R Q ->
    accumulator R -> physical_equality R -> unary_makers R ->
    texts X -> binding_texts X -> definitions R name_of var_of kind_of ->
    environments R name_of subkind_of -> result_flags -> alias_types R ->
    result_names R U ->
    forall (kept : DA.t -> DA.t -> Prop)
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : DA.t) (original_prim : P.t) (prim : P.binary_primitive)
      (a1 a2 arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t)
      (arg2_ty : T.t) (dbg : Debuginfo.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (arg1_m : simple) (ty1_m : flambda_type)
      (arg2_m : simple) (ty2_m : flambda_type) (x_m : variable),
      kept_by_add_variable kept ->
      original_prim = P.Binary prim a1 a2 ->
      simple_reads R a1 arg1_m ->
      simple_reads R a2 arg2_m ->
      accumulator_reads R dacc tenv ->
      simple_reads R arg1 arg1_m ->
      type_reads R arg1_ty ty1_m ->
      simple_reads R arg2 arg2_m ->
      type_reads R arg2_ty ty2_m ->
      argument_typed tenv arg1_m ty1_m ->
      argument_typed tenv arg2_m ty2_m ->
      FlambdaProversSpec.well_formed_input tenv ty1_m ->
      FlambdaProversSpec.well_formed_input tenv ty2_m ->
      binary_binds_premises R X var_of good good' dacc prim arg1 arg1_ty
        arg2 arg2_ty x tenv x_m arg1_m arg2_m ty1_m ty2_m ->
      if_returns
        (SimplifyPort.Simplify_binary_primitive.simplify_binary_primitive
           dacc original_prim prim arg1 arg1_ty arg2 arg2_ty dbg x)
        (fun r : SPR.t =>
           binary_binds_fully_answer R U kept good good' prim arg1_m arg2_m
             x_m tenv dacc r).
