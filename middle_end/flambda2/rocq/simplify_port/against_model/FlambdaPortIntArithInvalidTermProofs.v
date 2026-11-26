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


(* Proofs of the statements of FlambdaPortIntArithInvalidTermSpec.v. Nothing
   here needs review but that each theorem has the statement of its name.
   This file follows no file of the compiler.

   No [Axiom], no [Parameter], no [Admitted]. The contracts and the
   clauses are premises of the theorems, as the statements have them:
   they are not theorems, and [Print Assumptions] does not list them. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaKindModel FlambdaPrimitiveModel
  FlambdaPrimitiveSpec.
From OxCamlFlambda2 Require FlambdaModel.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvRefinementSpec FlambdaProversSpec
  FlambdaSimplifyPrimitivesSpec FlambdaSimplifyArithProofs.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive
  SimplifyPort.Simplify_primitive_result.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Number_adjuncts Or_invalid Simple Simplified_named
  Simplify_primitive_result Target_system.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithTableSpec
  FlambdaPortIntArithInvalidSpec FlambdaPortIntArithInvalidProofs
  FlambdaPortIntArithInvalidTermSpec.
From SimplifyPortAgainstModel Require Simplify_binary_primitive_named_locals.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* Two facts about one call, together                                       *)
(* ======================================================================== *)

(* Of one computation: if it returns, both hold of the value. By cases on
   the end of the run with one fuel and from one state. *)
Lemma if_returns_both {A : Type} (m : M A) (Q R : A -> Prop) :
  if_returns m Q -> if_returns m R -> if_returns m (fun a => Q a /\ R a).
Proof.
  intros HQ HR n s. generalize (HQ n s) (HR n s). unfold wp.
  destruct (run m n s) as [a s' | e s' | ]; simpl; auto.
Qed.

(* ======================================================================== *)
(* The model's theorem, as it is used                                       *)
(* ======================================================================== *)

(* The fourth conclusion of the model's [let_int_arith_tagged], at the
   port's operation read as the model's. *)
Lemma model_invalid (tenv : FlambdaTypingEnv.Typing_env.t)
    (op : P.binary_int_arith_op) (arg1_m arg2_m : FlambdaModel.simple)
    (ty1_m ty2_m : FlambdaTypeGrammar.flambda_type) :
  FlambdaSimplifyPrimitivesSpec.argument_type tenv arg1_m ty1_m ->
  FlambdaSimplifyPrimitivesSpec.argument_type tenv arg2_m ty2_m ->
  FlambdaProversSpec.well_formed_input tenv ty1_m ->
  FlambdaProversSpec.well_formed_input tenv ty2_m ->
  (forall i1 i2 : Z,
     possible_tagged_immediate tenv ty1_m i1 ->
     possible_tagged_immediate tenv ty2_m i2 ->
     eval_int_arith tagged_width (int_arith_op_of_port op) i1 i2 = None) ->
  model_let_is_invalid tenv op arg1_m arg2_m.
Proof.
  intros Hat1 Hat2 Hwf1 Hwf2 Hresults x declared body.
  exact (proj2 (proj2 (proj2
           (FlambdaSimplifyArithProofs.let_int_arith_tagged tenv x declared
              (int_arith_op_of_port op) arg1_m arg2_m ty1_m ty2_m body Hat1
              Hat2 Hwf1 Hwf2))) Hresults).
Qed.

(* ======================================================================== *)
(* 1. The right argument has known numbers, the left is not known           *)
(* ======================================================================== *)

Theorem term_invalid_right_known : term_invalid_right_known_statement.
Proof.
  intros numbering env_reads type_reads n machine_width value compatible
    Hzero Hone Hminus_one Hequal Hcreate nums known Hfold Hknown Hcovers op
    dacc original_term dbg arg1 arg1_ty arg2 arg2_ty result_var denv te
    Hdenv Hte Hlhs Hrhs Hwidth tenv ty1_m ty2_m Henv Hty1 Hty2 arg1_m arg2_m
    Hat1 Hat2 Hwf1 Hwf2.
  (* The coverage, on a run of [simplify] that returns. *)
  assert (Hcoverage :
    if_returns
      (SimplifyPort.Simplify_binary_primitive
         .Binary_int_arith_tagged_immediate.simplify op dacc original_term
         dbg arg1 arg1_ty arg2 arg2_ty result_var)
      (fun _ =>
         forall i : Z,
           possible_tagged_immediate tenv ty2_m i ->
           exists c : Num.t, In c known /\ value c = i)).
  { rewrite (simplify_is_its_named_locals op dacc original_term dbg arg1
               arg1_ty arg2 arg2_ty result_var).
    unfold Locals.simplify_with_named_locals.
    apply (if_returns_bind_value _ _ denv); [exact Hdenv | ].
    apply (if_returns_bind_value _ _ te); [exact Hte | ].
    (* The prover of the left argument: whatever it answers. *)
    apply if_returns_bind_any. intros proof1.
    (* The prover of the right argument: its answer, and the clause. *)
    eapply if_returns_bind.
    - exact (if_returns_both _ _ _ Hrhs
               (Hcovers te arg2_ty tenv ty2_m Henv Hty2)).
    - intros answer [Hanswer Hc]. apply if_returns_any. intros _.
      exact (Hc Hanswer). }
  (* With the theorem about [simplify], on the same run. *)
  eapply if_returns_weaken.
  - exact (if_returns_both _ _ _
             (simplify_invalid_is_sound machine_width value compatible Hzero
                Hone Hminus_one Hequal Hcreate nums known Hfold Hknown op
                dacc original_term dbg arg1 arg1_ty arg2 arg2_ty result_var
                denv te Hdenv Hte Hlhs Hrhs Hwidth)
             Hcoverage).
  - intros r [Hsound Hc] Hinvalid.
    apply (model_invalid tenv op arg1_m arg2_m ty1_m ty2_m Hat1 Hat2 Hwf1
             Hwf2).
    intros i1 i2 [Hrange _] Hi2.
    destruct (Hc i2 Hi2) as (c & Hin & <-).
    exact (Hsound Hinvalid c Hin i1 Hrange).
Qed.

(* ======================================================================== *)
(* 2 and 3. A prover answers that the type has no tagged immediate          *)
(* ======================================================================== *)

Theorem term_invalid_left_prover : term_invalid_left_prover_statement.
Proof.
  intros numbering env_reads type_reads n Hnone op dacc original_term dbg
    arg1 arg1_ty arg2 arg2_ty result_var denv te Hdenv Hte Hlhs tenv ty1_m
    ty2_m Henv Hty1 Hty2 arg1_m arg2_m Hat1 Hat2 Hwf1 Hwf2.
  rewrite (simplify_is_its_named_locals op dacc original_term dbg arg1
             arg1_ty arg2 arg2_ty result_var).
  unfold Locals.simplify_with_named_locals.
  apply (if_returns_bind_value _ _ denv); [exact Hdenv | ].
  apply (if_returns_bind_value _ _ te); [exact Hte | ].
  (* The prover of the left argument: its answer, and the clause. *)
  eapply if_returns_bind.
  - exact (if_returns_both _ _ _ Hlhs
             (Hnone te arg1_ty tenv ty1_m Henv Hty1)).
  - intros answer [Hanswer Hno]. apply if_returns_any. intros _.
    apply (model_invalid tenv op arg1_m arg2_m ty1_m ty2_m Hat1 Hat2 Hwf1
             Hwf2).
    intros i1 i2 Hi1 _. exfalso. exact (Hno Hanswer i1 Hi1).
Qed.

Theorem term_invalid_right_prover : term_invalid_right_prover_statement.
Proof.
  intros numbering env_reads type_reads n Hnone op dacc original_term dbg
    arg1 arg1_ty arg2 arg2_ty result_var denv te Hdenv Hte Hrhs tenv ty1_m
    ty2_m Henv Hty1 Hty2 arg1_m arg2_m Hat1 Hat2 Hwf1 Hwf2.
  rewrite (simplify_is_its_named_locals op dacc original_term dbg arg1
             arg1_ty arg2 arg2_ty result_var).
  unfold Locals.simplify_with_named_locals.
  apply (if_returns_bind_value _ _ denv); [exact Hdenv | ].
  apply (if_returns_bind_value _ _ te); [exact Hte | ].
  (* The prover of the left argument: whatever it answers. *)
  apply if_returns_bind_any. intros proof1.
  (* The prover of the right argument: its answer, and the clause. *)
  eapply if_returns_bind.
  - exact (if_returns_both _ _ _ Hrhs
             (Hnone te arg2_ty tenv ty2_m Henv Hty2)).
  - intros answer [Hanswer Hno]. apply if_returns_any. intros _.
    apply (model_invalid tenv op arg1_m arg2_m ty1_m ty2_m Hat1 Hat2 Hwf1
             Hwf2).
    intros i1 i2 _ Hi2. exfalso. exact (Hno Hanswer i2 Hi2).
Qed.

(* ======================================================================== *)
(* 4, 5 and 6. The other half: the port answers Invalid there               *)
(* ======================================================================== *)

Theorem ported_create_invalid_holds : ported_create_invalid_holds_statement.
Proof.
  intros dacc.
  unfold SimplifyPort.Simplify_primitive_result.create_invalid.
  apply if_returns_ret. reflexivity.
Qed.

(* The copy of [result_invalid]: two declared calls, of which nothing is
   needed, and then the declared [SPR.create_invalid]. *)
Lemma result_invalid_is_invalid (kind : K.t) (dacc : DA.t)
    (result_var : Bound_var.t) :
  create_invalid_is_invalid ->
  if_returns (Locals.result_invalid kind dacc result_var tt)
    is_invalid_result.
Proof.
  intros Hcreate_invalid. unfold Locals.result_invalid.
  apply if_returns_bind_any. intros dacc'.
  exact (Hcreate_invalid dacc').
Qed.

Theorem answers_invalid_left_prover : answers_invalid_left_prover_statement.
Proof.
  intros Hcreate_invalid op dacc original_term dbg arg1 arg1_ty arg2 arg2_ty
    result_var denv te Hdenv Hte Hlhs.
  rewrite (simplify_is_its_named_locals op dacc original_term dbg arg1
             arg1_ty arg2 arg2_ty result_var).
  unfold Locals.simplify_with_named_locals.
  apply (if_returns_bind_value _ _ denv); [exact Hdenv | ].
  apply (if_returns_bind_value _ _ te); [exact Hte | ].
  apply (if_returns_bind_value _ _ T.Invalid); [exact Hlhs | ].
  (* The prover of the right argument: whatever it answers. *)
  apply if_returns_bind_any. intros proof2.
  cbv zeta.
  destruct proof2; cbv beta iota;
    exact (result_invalid_is_invalid _ _ _ Hcreate_invalid).
Qed.

Theorem answers_invalid_right_prover : answers_invalid_right_prover_statement.
Proof.
  intros Hcreate_invalid op dacc original_term dbg arg1 arg1_ty arg2 arg2_ty
    result_var denv te Hdenv Hte Hrhs.
  rewrite (simplify_is_its_named_locals op dacc original_term dbg arg1
             arg1_ty arg2 arg2_ty result_var).
  unfold Locals.simplify_with_named_locals.
  apply (if_returns_bind_value _ _ denv); [exact Hdenv | ].
  apply (if_returns_bind_value _ _ te); [exact Hte | ].
  (* The prover of the left argument: whatever it answers. *)
  apply if_returns_bind_any. intros proof1.
  apply (if_returns_bind_value _ _ T.Invalid); [exact Hrhs | ].
  cbv zeta.
  destruct proof1; cbv beta iota;
    exact (result_invalid_is_invalid _ _ _ Hcreate_invalid).
Qed.
