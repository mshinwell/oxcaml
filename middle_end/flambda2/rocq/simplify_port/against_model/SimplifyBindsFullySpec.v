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


(* WHAT A RESULT GIVES TO A [Let], IN THE FORM THAT A [Let] TAKES WITH
   NO PREMISE OF ITS OWN ON WHAT FOLLOWS THE BINDING: the forms of the
   stronger theorems about the functions that bind the variable of a
   result. Seven definitions, one group of one claim, and one statement
   between two forms, which is proved (SimplifyBindsFullyProofs.v). NO
   STATEMENT OF THIS FILE IS OF A RUN OF SIMPLIFY.

   WHY. The statements of a [Let] take what [simplify_named] gives in
   the form [named_binds_as] (SimplifyNamedBindsAsSpec.v), and ask
   more as premises of their own: of the free names of the binding
   that is kept, of the accumulator that the result has, and of the
   environment that follows the [Let]. The theorems of
   SimplifyNamedBinaryBindsSpec.v and of the files below it conclude
   [named_binds] and [result_binds], which do not give these. The
   forms of this file say them, so that a theorem that concludes one
   of them gives a [Let] all that it asks of the binding.

   WHAT IS SAID MORE, of a result that is not Invalid.
   - THE FREE NAMES of the term that is kept read as the free
     variables of the term of the model that it reads as
     ([names_read], SimplifyExprUpReadingsSpec.v).
   - THE ACCUMULATOR OF THE RESULT KEEPS THE ACCUMULATOR GIVEN, under
     a relation [kept] that is an argument of the form. The form does
     not say what is kept: a statement that concludes the form is of
     EVERY relation that the calls of its function on the accumulator
     keep ([kept_by_add_variable], [kept_by_map_denv],
     [kept_by_merge_debuginfo]). These calls do not change the record
     of the uses of continuations; so the uses are kept in this way.
   - THE ENVIRONMENT THAT FOLLOWS THE [Let] IS ONE, for the two
     properties of the valuation with a list of outer places kept,
     for every list that the environment before knows
     ([let_starts_all], SimplifyEnvironmentAfterSpec.v). It keeps the
     environment before as a meet keeps an environment
     ([typing_env_kept], FlambdaMeetKeepsSpec.v: it fits; what fitted
     the environment before, was of a kind in it or was known to it,
     is so in this one). And every simple that may occur in terms
     under the environment before may occur in terms under it
     ([terms_kept], SimplifyBindingTermsSpec.v). These two are what a
     statement of the way down tells of the environment of a new use
     of a continuation; a [Let] owes them from its environment to the
     one of its body.
   AND LESS IS ASKED of the term, as in [named_binds_as]: an Invalid
   result asks [named_no_value] where [result_binds] asks
   [never_runs]; a result asks [named_as] where it asks [runs_as].

   THE DEFINITIONS.
   - [kept_by_add_variable kept], [kept_by_map_denv X kept]: the
     relation holds from an accumulator to what [DA.add_variable]
     returns of it, and to what [DA.map_denv] returns of it WITH
     EVERY FUNCTION THAT KEEPS THE TYPING ENVIRONMENT of the
     environment that it is given. NOT WITH EVERY FUNCTION: a
     relation that says something of the typing environment need not
     be kept by a function that changes it.
   - [kept_by_merge_debuginfo kept]: the same of what
     [DA.merge_debuginfo_rewrite] returns.
   - [binding_after kept R good good' tenv x kind d dacc dacc']: what
     is said of the accumulator [dacc'] of a result, [dacc] being the
     accumulator given.
   - [result_binds_fully], of a result of [simplify_primitive] and of
     the functions that it calls; [named_binds_fully], of an answer
     of [simplify_named]. They are [result_binds]
     (SimplifyResultBindsSpec.v) and [named_binds_as] with what is
     said more.

   THE CLAIM (the group [result_names]): the free names of the term
   that [SPR.create] keeps read as the free variables of every term
   of the model that the term kept reads as, UNDER A READING OF ITS
   OWN ([binary_result_reads]): a simple; a binary primitive of the
   three families on two simples; the arithmetic of tagged immediates
   and its complement. THAT IS WHAT THE THEOREMS ABOUT THE BINARY
   PRIMITIVES KEEP. IT IS NOT SAID OF EVERY TERM THAT
   [result_term_reads] READS, AND, WHERE THE NAMES ARE READ AS THE
   COMPILER KEEPS THEM, IS FALSE OF SOME: a primitive with an
   allocation mode ([Box_number]) has the variables of the regions of
   the mode among its free names, and they are not free variables of
   the model's term (a test outside this tree found it: the comment
   of the field). A theorem about such a primitive needs a claim of
   its own. It is ASSUMED, NOT PROVED, as the claims of
   SimplifyContractsSpec.v, whose head has the limits of every
   theorem over the contracts.

   THE STATEMENT ([named_binds_fully_gives_as_statement]): the form
   with more gives [named_binds_as], whatever [kept] is. So a theorem
   that concludes [named_binds_fully] feeds the [Let].

   WHICH FORM TO CONCLUDE. A theorem about [simplify_named] that is
   for a [Let] concludes [named_binds_fully]: from [named_binds] or
   [named_binds_as] alone, a statement of a [Let] keeps premises of
   its own on the accumulator of the result.

   REACH: reach not shown. No statement of this file is of a run of
   Simplify: the one statement is between two forms of what an answer
   says.

   NOT SAID: that a function of Simplify gives any of the forms. That
   is said by the theorems that conclude them, under their premises.

   This file follows no file of the compiler: it names the functions
   and the types of the Rocq text of Simplify, and writes out none of
   them. The lines that it names as read are named, and none is
   taken. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Bound_pattern Bound_var Debuginfo
  Downwards_acc Downwards_env Flambda Flambda2_types Or_invalid
  Removed_operations Simple Simplified_named Simplify_named_result
  Simplify_primitive_result.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypingEnv FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Export SimplifyNamedBindsAsSpec
  SimplifyExprUpReadingsSpec SimplifyBindingTermsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What the calls on the accumulator keep                                *)
(* ======================================================================== *)

(* [kept] holds from an accumulator to what [DA.add_variable] returns
   of it, whatever the variable and the type are. *)
Definition kept_by_add_variable (kept : DA.t -> DA.t -> Prop) : Prop :=
  forall (dacc : DA.t) (x : Bound_var.t) (ty : T.t),
    if_returns (SimplifyPort.decl.Downwards_acc.add_variable dacc x ty)
      (fun dacc' => kept dacc dacc').

(* [kept] holds from an accumulator to what [DA.map_denv] returns of
   it, WITH EVERY FUNCTION THAT KEEPS THE TYPING ENVIRONMENT: whatever
   environment the function is given, the typing environment of what
   it returns is the typing environment of the one given
   ([denv_typing_env], SimplifyExprReadingsSpec.v). *)
Definition kept_by_map_denv (X : expr_readings)
    (kept : DA.t -> DA.t -> Prop) : Prop :=
  forall (dacc : DA.t)
    (f : SimplifyPort.decl.Downwards_env.t ->
         M SimplifyPort.decl.Downwards_env.t),
    (forall denv : SimplifyPort.decl.Downwards_env.t,
       if_returns (f denv)
         (fun denv' => denv_typing_env X denv' = denv_typing_env X denv)) ->
    if_returns (SimplifyPort.decl.Downwards_acc.map_denv dacc f)
      (fun dacc' => kept dacc dacc').

(* [kept] holds from an accumulator to what
   [DA.merge_debuginfo_rewrite] returns of it, whatever the simple and
   the debugging information are. *)
Definition kept_by_merge_debuginfo (kept : DA.t -> DA.t -> Prop) : Prop :=
  forall (dacc : DA.t) (bound_to : Simple.t) (dbg : Debuginfo.t),
    if_returns
      (SimplifyPort.decl.Downwards_acc.merge_debuginfo_rewrite dacc bound_to
         dbg)
      (fun dacc' => kept dacc dacc').

(* ======================================================================== *)
(* 2. The accumulator of a result                                           *)
(* ======================================================================== *)

(* WHAT IS SAID OF THE ACCUMULATOR [dacc'] OF A RESULT, [dacc] being
   the accumulator that the function was given. [d] is the defining
   expression of the [Let], [x_m] its variable and [kind] its kind;
   [tenv] is the environment where the [Let] is; [good] and [good']
   are the properties of the valuation before and after it.
   - It keeps [dacc], under [kept].
   - It reads as ONE environment [tenv'] that keeps [tenv]
     ([typing_env_kept]: it fits; what fitted [tenv], was of a kind
     in it or was known to it, is so in [tenv']), under which every
     simple that may occur in terms under [tenv] may occur in terms
     ([terms_kept]), and that follows the [Let] at the two properties
     with a list of outer places kept, for every list that [tenv]
     knows ([let_starts_all]). *)
Definition binding_after (kept : DA.t -> DA.t -> Prop) (R : readings)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x_m : variable) (kind : flambda_kind) (d : named)
    (dacc dacc' : DA.t) : Prop :=
  kept dacc dacc'
  /\ exists tenv' : Typing_env.t,
       accumulator_reads R dacc' tenv'
       /\ typing_env_kept tenv tenv'
       /\ terms_kept tenv tenv'
       /\ let_starts_all good good' tenv x_m kind d tenv'.

(* ======================================================================== *)
(* 3. What a result gives the [Let], with more                              *)
(* ======================================================================== *)

(* [result_binds] of SimplifyResultBindsSpec.v, WITH THE READING OF
   THE TERM THAT IS KEPT GIVEN ([rd]), THE TWO WEAKER FORMS OF
   SimplifyNamedBindsAsSpec.v, AND MORE: the free names of the term
   kept, and [binding_after] of the accumulator of the result, [dacc]
   being the accumulator given. A RESULT THAT IS REWRITTEN IS
   REJECTED, as in [result_binds]. *)
Definition result_binds_fully
    (rd : SimplifyPort.decl.Simplified_named.simplified_named -> named ->
          Prop)
    (U : up_readings) (kept : DA.t -> DA.t -> Prop)
    (good good' : Typing_env.t -> static_env -> env -> Prop) (R : readings)
    (x_m : variable) (kind : flambda_kind) (tenv : Typing_env.t) (d : named)
    (dacc : DA.t) (r : SPR.t) : Prop :=
  match r with
  | SimplifyPort.decl.Simplified_named.Rewritten _ => False
  | SimplifyPort.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | SimplifyPort.decl.Or_invalid.Invalid => named_no_value good tenv kind d
    | SimplifyPort.decl.Or_invalid.Ok sn =>
      (exists d' : named,
         rd (SimplifyPort.decl.Simplified_named.named sn) d'
         /\ named_as good tenv kind d d'
         /\ names_read U (SimplifyPort.decl.Simplified_named.free_names sn)
              (FlambdaBindersSpec.free_variables_of_named d'))
      /\ binding_after kept R good good' tenv x_m kind d dacc
           (SPR.dacc simplified)
    end
  end.

(* [named_binds_as] of SimplifyNamedBindsAsSpec.v, WITH MORE: the free
   names of the binding that is kept, and [binding_after] of what
   [SNR.dacc] returns of the result, [dacc] being the accumulator that
   [simplify_named] was given. Each getter is asked if it returns. *)
Definition named_binds_fully
    (rd : SimplifyPort.decl.Simplified_named.simplified_named -> named ->
          Prop)
    (U : up_readings) (kept : DA.t -> DA.t -> Prop) (R : readings)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (x_m : variable) (kind : flambda_kind) (tenv : Typing_env.t) (d : named)
    (pattern : SimplifyPort.decl.Bound_pattern.t) (original : Named.t)
    (dacc : DA.t)
    (answer :
       SimplifyPort.decl.Simplified_named.or_rewritten
         (SimplifyPort.decl.Or_invalid.t SNR.t
          * SimplifyPort.decl.Removed_operations.t))
    : Prop :=
  match answer with
  | SimplifyPort.decl.Simplified_named.Rewritten _ => False
  | SimplifyPort.decl.Simplified_named.Simplified (outcome, _) =>
    match outcome with
    | SimplifyPort.decl.Or_invalid.Invalid => named_no_value good tenv kind d
    | SimplifyPort.decl.Or_invalid.Ok named_result =>
      if_returns (SNR.bindings_to_place named_result)
        (fun bindings =>
           exists (sn : SimplifyPort.decl.Simplified_named.t) (d' : named),
             bindings
             = [SimplifyPort.decl.Simplified_named.Keep_binding pattern sn
                  (Some original)]
             /\ rd (SimplifyPort.decl.Simplified_named.named sn) d'
             /\ named_as good tenv kind d d'
             /\ names_read U (SimplifyPort.decl.Simplified_named.free_names sn)
                  (FlambdaBindersSpec.free_variables_of_named d'))
      /\ if_returns (SNR.dacc named_result)
           (binding_after kept R good good' tenv x_m kind d dacc)
    end
  end.

(* THE FORM WITH MORE GIVES THE FORM THAT THE [Let] TAKES, whatever
   [kept] is. *)
Definition named_binds_fully_gives_as_statement : Prop :=
  forall (rd : SimplifyPort.decl.Simplified_named.simplified_named ->
               named -> Prop)
    (U : up_readings) (kept : DA.t -> DA.t -> Prop) (R : readings)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (x_m : variable) (kind : flambda_kind) (tenv : Typing_env.t) (d : named)
    (pattern : SimplifyPort.decl.Bound_pattern.t) (original : Named.t)
    (dacc : DA.t)
    (answer :
       SimplifyPort.decl.Simplified_named.or_rewritten
         (SimplifyPort.decl.Or_invalid.t SNR.t
          * SimplifyPort.decl.Removed_operations.t)),
    named_binds_fully rd U kept R good good' x_m kind tenv d pattern original
      dacc answer ->
    named_binds_as rd good tenv kind d pattern original answer.

(* ======================================================================== *)
(* 4. The free names of the term that a result keeps                        *)
(* ======================================================================== *)

(* THE TERMS THAT THE CLAIM IS OF, AS THE MODEL'S: a simple that
   reads; a primitive that [primitive_reads] reads
   (SimplifyReadingsSpec.v: the arithmetic of tagged immediates on two
   simples, and the complement of a tagged immediate); a binary
   primitive of the three families ([binary_primitive_reads]) on two
   simples that read. It is [result_term_reads] of
   SimplifyResultBindsSpec.v WITHOUT ITS TWO PARTS FOR THE UNARY
   PRIMITIVES: no term that this reading reads has an allocation
   mode. *)
Definition binary_result_reads (R : readings)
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
  | SimplifyPort.decl.Simplified_named.Set_of_closures _ _
  | SimplifyPort.decl.Simplified_named.Rec_info _ =>
    False
  end.

Record result_names (R : readings) (U : up_readings) : Prop := {
  (* [SPR.create]: where the result returned is [Simplified] with a
     term, the free names that the term kept has read as the free
     variables of every term of the model that it reads as BY
     [binary_result_reads]. OF A RESULT THAT IS REWRITTEN OR INVALID
     THE FIELD SAYS NOTHING (those cases are [True]): it does not
     exclude one. *)
  (* ASSUMED. Read: simplify/simplify_primitive_result.ml 27 to 33,
     and simplify/simplified_named.ml 38 to 61 (the free names kept
     are those of the term given); terms/flambda_primitive.ml (the
     free names of a primitive are those of its arguments and, where
     it has one, of its allocation mode). MAY FAIL IF the reading of a
     set of names has a variable that the term has not, or has not
     one that it has; or if a term reads as one with other free
     variables.
     Tested outside this tree (tests 72 and 72b), on terms built by
     hand, the names read as every variable of the set at every name
     mode, by the fold over the set, each variable read by the
     tests' converter of variables. READ IN THE SOURCES, NOT OBSERVED
     BY THE TESTS: the sets are those that [Simplified_named.create]
     makes, the free names of the term given, with no variable of a
     count of zero; on such a set the fold visits the variables that
     the reading meant by [names_of] is of (those with an occurrence
     at some name mode). WHAT THE INPUTS SUPPORT: on them, the names
     of the set and the free variables of the model's term agree,
     under the tests' two converters. THEY DO NOT SHOW that the
     readings of the names, of a variable, of a simple and of a
     primitive fit together: the tests do not take them from the
     statement. OBSERVED:
     76 inputs of this reading, none against it (20 simples:
     variables, a symbol, constants; 40 binary primitives of the
     three families, on variables, constants, a symbol, the same
     variable twice; 16 complements of a tagged immediate, of a
     variable and of a constant); two controls differ on each. The
     tests do not decide whether a primitive reads. TEST 72 FOUND 4
     INPUTS OF 4 AGAINST THE CLAIM SAID OF [result_term_reads]: at
     [Box_number] with the heap mode, whose allocation mode has the
     variable of a region, which is among the names and is not a
     free variable of the model's term (the names kept have 2
     variables, the model's term has 1). *)
  names_of_create :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns (SPR.create term try_reify dacc)
        (fun r =>
           match r with
           | SimplifyPort.decl.Simplified_named.Simplified simplified =>
             match SPR.simplified_named simplified with
             | SimplifyPort.decl.Or_invalid.Ok sn =>
               forall d' : named,
                 binary_result_reads R
                   (SimplifyPort.decl.Simplified_named.named sn) d' ->
                 names_read U
                   (SimplifyPort.decl.Simplified_named.free_names sn)
                   (FlambdaBindersSpec.free_variables_of_named d')
             | SimplifyPort.decl.Or_invalid.Invalid => True
             end
           | SimplifyPort.decl.Simplified_named.Rewritten _ => True
           end)
}.
