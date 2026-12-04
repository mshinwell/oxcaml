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

(* THE DATA OF A TERM IS MONOTONE IN THE DATA OF ITS PARTS.

   What it is for. The data of a term ([term_data],
   SimplifyExprFormsSpec.v) is read through a work ([in_work]): at each
   constructor a field of the work is given the data of the parts of the
   term (the inner data) and says what the simplified expression must
   be. Where the data at an [Apply] is to be a fixed point (the data of
   an inlined call is the data of a term that is not a part of the
   call), the step must give more data from more data. These statements
   say that it does at the fields in the tree:
   - each field in the tree gives its data at larger inner data
     ([let_data_at_mono_statement] and the five after it): each asks its
     inner data only in positive places (as one conjunct, of one
     simplified expression); the field of a recursive [Let_cont] asks no
     data of its handlers at all;
   - so the work in the tree has the four fields monotone
     ([the_work_fields_mono_statement]);
   - and, at a work whose four fields are monotone, the data of every
     term is monotone in the field of an [Apply]
     ([term_data_apply_mono_statement]): a larger family of data at the
     calls gives larger data at every term.
   "Larger" is one way: every data of the smaller is a data of the
   larger, at every environment and simplified expression ([inner_le]).

   This file names Simplify's Rocq text of record (the clauses in the tree)
   and follows no file of the compiler. *)

From Simplify Require Import Port_monad Kit_laws.
From SimplifyAgainstModel Require Import SimplifyExprFormsSpec
  SimplifyExprCorrectSpec.
From SimplifyAgainstModel Require SimplifyLetClausesSpec
  SimplifyLetContUpClausesSpec SimplifyLetContKeptUpClausesSpec
  SimplifyLetContKeptExtraUpClausesSpec SimplifyLetContRecursiveUpClausesSpec
  SimplifyLetStaticCaseSpec.

Local Abbreviation TEm := FlambdaTypingEnv.Typing_env.t.
Local Abbreviation SEt := Simplify.decl.Simplified_expr.t.
Local Abbreviation GRt := SimplifyLetStaticCaseSpec.static_readings.

(* ======================================================================== *)
(* 1. Larger data                                                           *)
(* ======================================================================== *)

(* Every data of [D] is a data of [D']. *)
Definition inner_le (D D' : inner_data) : Prop :=
  forall (tenv : TEm) (se : SEt), D tenv se -> D' tenv se.

(* The four fields of [W] that take inner data give more at larger
   inner data. *)
Definition work_mono (W : in_work) : Prop :=
  (forall D D' tenv x kind d b se,
     inner_le D D' ->
     let_data W D tenv x kind d b se -> let_data W D' tenv x kind d b se)
  /\ (forall Dh Dh' Db Db' tenv k h b se,
        inner_le Dh Dh' -> inner_le Db Db' ->
        let_cont_data W Dh Db tenv k h b se ->
        let_cont_data W Dh' Db' tenv k h b se)
  /\ (forall Dk Dk' Db Db' tenv hs b se,
        (forall k, inner_le (Dk k) (Dk' k)) -> inner_le Db Db' ->
        let_cont_recursive_data W Dk Db tenv hs b se ->
        let_cont_recursive_data W Dk' Db' tenv hs b se)
  /\ (forall D D' tenv bs se,
        inner_le D D' ->
        let_static_data W D tenv bs se -> let_static_data W D' tenv bs se).

(* [W] with its field of an [Apply] set to [A]. *)
Definition with_apply (W : in_work)
    (A : TEm -> FlambdaModel.apply_expr -> SEt -> Prop) : in_work :=
  {| let_data := let_data W; let_cont_data := let_cont_data W;
     let_cont_recursive_data := let_cont_recursive_data W;
     apply_data := A; let_static_data := let_static_data W |}.

(* ======================================================================== *)
(* 2. The fields in the tree                                                     *)
(* ======================================================================== *)

Definition let_data_at_mono_statement : Prop :=
  forall St s R X good D D' tenv x kind d b se,
    inner_le D D' ->
    SimplifyLetClausesSpec.let_data_at St s R X good D tenv x kind d b se ->
    SimplifyLetClausesSpec.let_data_at St s R X good D' tenv x kind d b se.

Definition let_cont_data_of_mono_statement : Prop :=
  forall X Dh Dh' Db Db' tenv k h b se,
    inner_le Dh Dh' -> inner_le Db Db' ->
    SimplifyLetContUpClausesSpec.let_cont_data_of X Dh Db tenv k h b se ->
    SimplifyLetContUpClausesSpec.let_cont_data_of X Dh' Db' tenv k h b se.

Definition let_cont_kept_data_of_mono_statement : Prop :=
  forall X good Dh Dh' Db Db' tenv k h b se,
    inner_le Dh Dh' -> inner_le Db Db' ->
    SimplifyLetContKeptUpClausesSpec.let_cont_kept_data_of X good Dh Db tenv k
      h b se ->
    SimplifyLetContKeptUpClausesSpec.let_cont_kept_data_of X good Dh' Db' tenv
      k h b se.

Definition let_cont_kept_extra_data_of_mono_statement : Prop :=
  forall X Dh Dh' Db Db' tenv k se,
    inner_le Dh Dh' -> inner_le Db Db' ->
    SimplifyLetContKeptExtraUpClausesSpec.let_cont_kept_extra_data_of X Dh Db
      tenv k se ->
    SimplifyLetContKeptExtraUpClausesSpec.let_cont_kept_extra_data_of X Dh' Db'
      tenv k se.

(* The data of the handlers is not asked: any family will do. *)
Definition let_cont_rec_data_of_mono_statement : Prop :=
  forall X Dk Dk' Db Db' tenv hs b se,
    inner_le Db Db' ->
    SimplifyLetContRecursiveUpClausesSpec.let_cont_rec_data_of X Dk Db tenv hs
      b se ->
    SimplifyLetContRecursiveUpClausesSpec.let_cont_rec_data_of X Dk' Db' tenv
      hs b se.

Definition let_static_data_at_mono_statement : Prop :=
  forall St s X G good D D' tenv bs se,
    inner_le D D' ->
    SimplifyLetStaticCaseSpec.let_static_data_at St s X G good D tenv bs se ->
    SimplifyLetStaticCaseSpec.let_static_data_at St s X G good D' tenv bs se.

(* So the work in the tree (and every work with its four fields) has them
   monotone. *)
Definition the_work_fields_mono_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Gs : ocaml_state -> GRt)
    (good : good_type) (s : ocaml_state),
    work_mono (the_work St Rs Xs Gs good s).

(* ======================================================================== *)
(* 3. The data of a term                                                    *)
(* ======================================================================== *)

(* At a work whose four fields are monotone, the data of every term is
   monotone in the field of an [Apply]. *)
Definition term_data_apply_mono_statement : Prop :=
  forall (R : readings) (X : expr_readings) (S : switch_readings)
    (W : in_work) (A A' : TEm -> FlambdaModel.apply_expr -> SEt -> Prop)
    (good : good_type),
    work_mono W ->
    (forall tenv ap se, A tenv ap se -> A' tenv ap se) ->
    forall (e : FlambdaModel.expr) (tenv : TEm) (se : SEt),
      term_data R X S (with_apply W A) good e tenv se ->
      term_data R X S (with_apply W A') good e tenv se.
