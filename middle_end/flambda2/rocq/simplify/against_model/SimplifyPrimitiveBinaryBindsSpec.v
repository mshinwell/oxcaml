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


(* The theorem here, proved in SimplifyPrimitiveBinaryBindsProofs.v, is about
   [simplify_primitive] (Simplify_primitive.v) at a binary primitive
   [P.Binary prim o1 o2]. README.md explains the terms reading, contract,
   model and Rocq text of Simplify.

   [simplify_primitive] gets the type and canonical element of each argument
   from [Simplify_simple.simplify_simple]. On a mismatch of kinds
   ([arg_kind_mismatch]) the result is Invalid, or a fatal error when the
   checks of kinds are on. Otherwise, if [try_cse] finds the primitive among
   the common subexpressions, it makes the result; if not, it may record it,
   and [Simplify_binary_primitive.simplify_binary_primitive] simplifies it.

   If [simplify_primitive] returns a result [r], [binary_binds_answer] holds
   of [r] for the model's term on [o1_m] and [o2_m], the readings of the
   original arguments, not of their canonical elements. For the arithmetic
   and comparison of tagged immediates and for physical equality, this is
   [result_binds] with [does_not_reify]; for any other primitive it is [True].

   The theorem assumes the seventeen groups of contracts of
   [binary_primitive_binds_statement], [simples], [primitive_texts],
   [primitive_checks], the four premises of
   [arg_kind_mismatch_answer_statement], and [accumulator_reads R dacc tenv].
   It assumes that [tenv] has well formed types and has [o1_m] and [o2_m] at
   the normal name mode, that the result variable has the reading [x_m] at
   the normal name mode, and [cse_finds_nothing] and [premises_after_cse]. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive Simplify.Simplify_primitive
  Simplify.Simplify_simple.
Require Simplify.env.Downwards_acc Simplify.env.Downwards_env.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive Name
  Name_mode Simple Simplify_binary_primitive Simplify_primitive_result
  Simplify_simple Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSubkindSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel FlambdaPrimitiveSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypingEnv FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvRefinementSpec FlambdaMeetSpec
  FlambdaSimplifyPrimitivesSpec.
From SimplifyAgainstModel Require Export
  SimplifyBinaryPrimitiveBindsSpec SimplifySimpleContractsSpec
  SimplifyArgKindMismatchSpec.
Import ListNotations.

(* A short name of the file of the text. *)
Module SP := Simplify.Simplify_primitive.

(* ======================================================================== *)
(* 1. Five declared functions run as their texts                            *)
(* ======================================================================== *)

(* Five declared functions run as their texts ([runs_as_text],
   SimplifyExprContractsSpec.v): two functions of Simplify, and the three
   by which [try_cse] updates the accumulator on a miss. Compiler files
   are under middle_end/flambda2/. *)
Record primitive_texts (X : expr_readings) : Prop := {
  (* [Simplify_simple.simplify_simple] runs as its text, lines 74 to 83
     of Simplify_simple.v, from simplify/simplify_simple.ml lines 38 to
     45. *)
  text_simplify_simple :
    forall (dacc : DA.t) (simple : Simple.t)
      (mode : Simplify.decl.Name_mode.t),
      runs_as_text
        (Simplify.decl.Simplify_simple.simplify_simple dacc simple mode)
        (fun answer => answer)
        (Simplify.Simplify_simple.simplify_simple dacc simple mode);
  (* [Simplify_binary_primitive.simplify_binary_primitive] runs as its
     text: lines 2272 to 2304 of Simplify_binary_primitive.v and the
     functions of that file that they call, from
     simplify/simplify_binary_primitive.ml lines 1241 to 1270. *)
  text_simplify_binary_primitive :
    forall (dacc : DA.t) (original_prim : P.t) (prim : P.binary_primitive)
      (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
      (dbg : Debuginfo.t) (x : Bound_var.t),
      runs_as_text
        (Simplify.decl.Simplify_binary_primitive.simplify_binary_primitive
           dacc original_prim prim arg1 arg1_ty arg2 arg2_ty dbg x)
        (fun r => r)
        (Simplify.Simplify_binary_primitive.simplify_binary_primitive
           dacc original_prim prim arg1 arg1_ty arg2 arg2_ty dbg x);
  (* [DA.map_denv] runs as its text, lines 234 to 237 of
     env/Downwards_acc.v, from simplify/env/downwards_acc.ml line 122.
     The claim compares results through [da_text]. *)
  text_da_map_denv :
    forall (dacc : Simplify.decl.Downwards_acc.t)
      (f : Simplify.decl.Downwards_env.t ->
           M Simplify.decl.Downwards_env.t),
      runs_as_text (Simplify.decl.Downwards_acc.map_denv dacc f)
        (da_text X)
        (Simplify.env.Downwards_acc.map_denv (da_text X dacc) f);
  (* [DA.merge_debuginfo_rewrite] runs as its text, lines 729 to 740 of
     env/Downwards_acc.v, from simplify/env/downwards_acc.ml lines 275 to
     284, through [da_text] as above. *)
  text_da_merge_debuginfo_rewrite :
    forall (dacc : Simplify.decl.Downwards_acc.t) (bound_to : Simple.t)
      (dbg : Debuginfo.t),
      runs_as_text
        (Simplify.decl.Downwards_acc.merge_debuginfo_rewrite dacc
           bound_to dbg)
        (da_text X)
        (Simplify.env.Downwards_acc.merge_debuginfo_rewrite
           (da_text X dacc) bound_to dbg);
  (* [DE.add_cse] runs as its text, lines 1349 to 1370 of
     env/Downwards_env.v, from simplify/env/downwards_env.ml lines 610 to
     626, through [de_text]. *)
  text_de_add_cse :
    forall (denv : Simplify.decl.Downwards_env.t)
      (prim : P.Eligible_for_cse.t) (bound_to : Simple.t)
      (mode : Simplify.decl.Name_mode.t),
      runs_as_text
        (Simplify.decl.Downwards_env.add_cse denv prim bound_to mode)
        (de_text X)
        (Simplify.env.Downwards_env.add_cse (de_text X denv) prim
           bound_to mode)
}.

(* ======================================================================== *)
(* 2. The checks that [simplify_primitive] makes                            *)
(* ======================================================================== *)

(* Three contracts about the checks that [simplify_primitive] makes.
   [kind_of] gives the model's kind for a kind of the compiler, as in
   SimplifyBindingSpec.v. *)
Record primitive_checks (kind_of : K.t -> flambda_kind) : Prop := {
  (* [K.equal] answers true exactly of two kinds to which [kind_of] gives
     one kind of the model. In kinds/flambda_kind.ml, lines 58 to 62 make
     a kind one of four constructors, as in the model's [flambda_kind],
     and lines 98 to 103 make [K.equal] test that Stdlib.compare of the
     two kinds answers 0. The claim is false of a [kind_of] that gives one
     kind of the model to two different kinds of the compiler. *)
  kinds_equal :
    forall k1 k2 : K.t,
      if_returns (K.equal k1 k2)
        (fun same => same = true <-> kind_of k1 = kind_of k2);
  (* For a primitive to which [binary_primitive_reads] gives a model
     counterpart, [P.args_kind_of_binary_primitive] can return only pairs
     of kinds to which [kind_of] gives the kinds that the model's primitive
     takes. The compiler's function is at terms/flambda_primitive.ml lines
     2040 to 2066, the model's at rocq/semantics/FlambdaPrimitiveLawsSpec.v
     lines 437 to 446. *)
  binary_arg_kinds :
    forall (prim : P.binary_primitive)
      (prim_m : FlambdaPrimitiveModel.binary_primitive),
      binary_primitive_reads prim = Some prim_m ->
      if_returns (P.args_kind_of_binary_primitive prim)
        (fun kinds =>
           (kind_of (fst kinds), kind_of (snd kinds))
           = FlambdaPrimitiveLawsSpec.args_kind_of_binary_primitive prim_m);
  (* Physical equality of two simples answers true only of equal
     simples. The Rocq text's monad declares [phys_equal] with no rule for
     it, at monad/real/Port_monad.v line 562; the extracted program uses the
     physical equality of OCaml, at monad/id/Port_monad.v lines 318 and
     319. *)
  same_simple :
    forall a b : Simple.t,
      if_returns (Simplify.Port_monad.phys_equal a b)
        (fun same => same = true -> a = b)
}.

(* ======================================================================== *)
(* 3. The premises on what the calls return                                 *)
(* ======================================================================== *)

(* [holds] is true of the types and canonical elements that the calls of
   [Simplify_simple.simplify_simple] at the normal name mode return for
   [o1] and [o2], whenever both return, each at every fuel and state. *)
Definition arguments_simplified (dacc : DA.t) (o1 o2 : Simple.t)
    (holds : T.t -> Simple.t -> T.t -> Simple.t -> Prop) : Prop :=
  if_returns
    (Simplify.decl.Simplify_simple.simplify_simple dacc o1
       Simplify.decl.Name_mode.normal)
    (fun answer1 =>
       if_returns
         (Simplify.decl.Simplify_simple.simplify_simple dacc o2
            Simplify.decl.Name_mode.normal)
         (fun answer2 =>
            holds (fst answer1) (snd answer1) (fst answer2) (snd answer2))).

(* For whatever the two calls of [Simplify_simple.simplify_simple]
   return, [apply_cse] answers [None], if it returns, for the primitive
   on the two canonical elements. *)
Definition cse_finds_nothing (dacc : DA.t) (prim : P.binary_primitive)
    (o1 o2 : Simple.t) : Prop :=
  arguments_simplified dacc o1 o2
    (fun _ a1 _ a2 =>
       if_returns (SP.apply_cse dacc (P.Binary prim a1 a2))
         (fun found => found = None)).

(* For whatever the two calls of [Simplify_simple.simplify_simple]
   return, if [try_cse] then returns [Not_applied dacc'],
   [binary_binds_premises] holds of [dacc'], the canonical elements and
   their types. It is asked only at readings where [ty1_m] is the type of
   [o1_m] and [arg1_m] its canonical element, likewise for the second
   argument, and the two types have the kinds that the model's primitive
   takes. *)
Definition premises_after_cse (R : readings) (X : expr_readings)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (good good' : Typing_env.t -> static_env -> env -> Prop) (dacc : DA.t)
    (prim : P.binary_primitive) (o1 o2 : Simple.t) (dbg : Debuginfo.t)
    (x : Bound_var.t) (tenv : Typing_env.t) (x_m : variable)
    (o1_m o2_m : simple) : Prop :=
  arguments_simplified dacc o1 o2
    (fun ty1 a1 ty2 a2 =>
       if_returns
         (SP.try_cse dacc dbg (P.Binary prim a1 a2)
            Simplify.decl.Name_mode.normal x)
         (fun answer =>
            match answer with
            | SP.Applied _ => True
            | SP.Not_applied dacc' =>
              forall (prim_m : FlambdaPrimitiveModel.binary_primitive)
                (arg1_m arg2_m : simple) (ty1_m ty2_m : flambda_type),
                binary_primitive_reads prim = Some prim_m ->
                simple_reads R a1 arg1_m ->
                type_reads R ty1 ty1_m ->
                simple_reads R a2 arg2_m ->
                type_reads R ty2 ty2_m ->
                argument_type tenv o1_m ty1_m ->
                canonical_in_terms tenv o1_m arg1_m ->
                argument_type tenv o2_m ty2_m ->
                canonical_in_terms tenv o2_m arg2_m ->
                (FlambdaTypeGrammar.kind ty1_m, FlambdaTypeGrammar.kind ty2_m)
                = FlambdaPrimitiveLawsSpec.args_kind_of_binary_primitive prim_m ->
                binary_binds_premises R X var_of good good' dacc' prim a1
                  ty1 a2 ty2 x tenv x_m arg1_m arg2_m ty1_m ty2_m
            end)).

(* A premise that the statement does not take: for whatever the two
   calls return, [arg_kind_mismatch] answers, if it returns, that no
   kind differs. It is a fallback for the four premises of
   [arg_kind_mismatch_answer_statement], should one of them be false. *)
Definition mismatch_not_found (dacc : DA.t) (prim : P.binary_primitive)
    (o1 o2 : Simple.t) : Prop :=
  arguments_simplified dacc o1 o2
    (fun ty1 _ ty2 _ =>
       if_returns (P.args_kind_of_binary_primitive prim)
         (fun kinds =>
            if_returns
              (SP.arg_kind_mismatch (P.Binary prim o1 o2)
                 [(ty1, fst kinds); (ty2, snd kinds)])
              (fun mismatch => mismatch = false))).

(* ======================================================================== *)
(* 4. The statement                                                         *)
(* ======================================================================== *)

(* The primitive is [prim] on [o1] and [o2], which have the readings
   [o1_m] and [o2_m]. The conclusion is [binary_binds_answer] for the
   model's term on [o1_m] and [o2_m]. *)

(* CR-someday mshinwell: No witness yet shows that [cse_finds_nothing] and
   [premises_after_cse] can hold, nor that all the premises can hold
   together. SimplifyBindsWitnessSpec.v shows only that the premises about
   the model hold together, of two closed instances. *)
Definition simplify_prim_binary_binds_statement : Prop :=
  forall (R : readings) (Q : result_readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option name)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    numbers R -> sets R -> lists -> makers R -> provers R ->
    comparisons R -> results Q -> result_makers R Q ->
    accumulator R -> physical_equality R -> unary_makers R ->
    texts X -> binding_texts X -> definitions R name_of var_of kind_of ->
    environments R name_of subkind_of -> result_flags -> alias_types R ->
    simples R -> primitive_texts X -> primitive_checks kind_of ->
    Simplify.contracts.Port_monad.mk_ref_holds ->
    Simplify.contracts.Port_monad.set_holds ->
    Simplify.contracts.List.iter_is_its_text ->
    writes_no_reference ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : DA.t) (prim : P.binary_primitive) (o1 o2 : Simple.t)
      (dbg : Debuginfo.t) (x : Bound_var.t) (tenv : Typing_env.t)
      (o1_m o2_m : simple) (x_m : variable),
      accumulator_reads R dacc tenv ->
      simple_reads R o1 o1_m ->
      simple_reads R o2 o2_m ->
      Typing_env.mem_simple (Some Name_mode.normal) tenv o1_m = true ->
      Typing_env.mem_simple (Some Name_mode.normal) tenv o2_m = true ->
      types_well_formed tenv ->
      (* CR-someday mshinwell: This premise puts the result variable at the
         normal name mode; the theorem does not cover a result variable at
         another name mode. *)
      bound_variable_reads var_of x x_m ->
      (* CR-someday mshinwell: The theorem does not cover a primitive that
         [apply_cse] finds among the common subexpressions; [try_cse] then
         makes the result, with [try_reify] true. How often Simplify finds
         one on a term is not known. *)
      cse_finds_nothing dacc prim o1 o2 ->
      premises_after_cse R X var_of good good' dacc prim o1 o2 dbg x tenv
        x_m o1_m o2_m ->
      if_returns (SP.simplify_primitive dacc (P.Binary prim o1 o2) dbg x)
        (fun r : SPR.t =>
           binary_binds_answer R good good' prim o1_m o2_m x_m tenv r).
