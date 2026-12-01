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


(* The proof of the statement of SimplifyPhysEqualSpec.v. Nothing here
   needs review but that the theorem has the statement of its name.
   Nothing is assumed in this file: the readings, the three groups of
   contracts and the premises of the statement are premises of the
   theorem, as the statement has them. This file follows no file of the
   compiler. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaPrimitiveModel
  FlambdaPrimitiveSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProversSpec FlambdaSimplifyPrimitivesSpec
  FlambdaSimplifyPrimitivesProofs FlambdaSimplifyPassSpec
  FlambdaSimplifyPassProofs.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_primitive Simple
  Simplified_named Or_invalid Simplify_primitive_result Target_ocaml_int
  Target_system.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyOutcomeSpec SimplifyOutcomeProofs
  SimplifyReadingsSpec SimplifyContractsSpec SimplifyTactics
  SimplifyAccumulatorContractsSpec SimplifyPhysEqualContractsSpec
  SimplifyPhysEqualSpec.
Import ListNotations.

(* The type of the two booleans is no alias. *)
Lemma any_naked_bool_no_alias :
  FlambdaTypeGrammar.get_alias_opt FlambdaTypeGrammar.any_naked_bool = None.
Proof. reflexivity. Qed.

(* The type of the two booleans shows no one constant. *)
Lemma any_naked_bool_not_singleton :
  FlambdaTypeGrammar.must_be_singleton FlambdaTypeGrammar.any_naked_bool
  = Some None.
Proof. reflexivity. Qed.

(* Every value of physical equality is 0 or 1, so it has the type of the
   two booleans. *)
Lemma phys_equal_stays_correct (tenv : FlambdaTypingEnv.Typing_env.t)
    (op : P.equality_comparison) (arg1_m arg2_m : FlambdaModel.simple) :
  outcome_correct tenv (phys_equal op arg1_m arg2_m)
    (FlambdaSimplifyPassSpec.Stays_with_type
       FlambdaTypeGrammar.any_naked_bool).
Proof.
  apply (proj2 (outcome_correct_is_the_models tenv _ _)).
  apply FlambdaSimplifyPassProofs.yields_bool_sound.
  intros statics hp hp' rd rd' vars v Hexec.
  destruct
    (FlambdaSimplifyPrimitivesProofs.phys_equal_exec statics hp hp' rd rd'
       vars (equality_of_compiler op) arg1_m arg2_m v Hexec)
    as (v1 & v2 & _ & _ & _ & _ & [Hprim | (same & _ & ->)]).
  - exact
      (FlambdaSimplifyPassProofs.phys_equal_yields_bool statics
         (equality_of_compiler op) [v1; v2] v Hprim).
  - destruct op, same; auto.
Qed.

(* Where the model's prover proves [b], the term may become the constant
   of the answer for [op]. *)
Lemma phys_equal_simple_correct (tenv : FlambdaTypingEnv.Typing_env.t)
    (op : P.equality_comparison) (arg1_m arg2_m : FlambdaModel.simple)
    (ty1_m ty2_m : FlambdaTypeGrammar.flambda_type) (b : bool) :
  FlambdaSimplifyPrimitivesSpec.argument_type tenv arg1_m ty1_m ->
  FlambdaSimplifyPrimitivesSpec.argument_type tenv arg2_m ty2_m ->
  FlambdaProversSpec.well_formed_input tenv ty1_m ->
  FlambdaProversSpec.well_formed_input tenv ty2_m ->
  FlambdaProvers.Provers.prove_physical_equality tenv ty1_m ty2_m
  = Some (FlambdaProvers.Proof_of_property.Proved b) ->
  outcome_correct tenv (phys_equal op arg1_m arg2_m)
    (FlambdaSimplifyPassSpec.Becomes_simple
       (FlambdaSimplifyPassSpec.naked_bool_const
          match op with P.Eq_ => b | P.Neq_ => negb b end)).
Proof.
  intros Hty1 Hty2 Hwf1 Hwf2 Hprove x declared body.
  pose proof
    (FlambdaSimplifyPrimitivesProofs.let_phys_equal tenv x declared
       (equality_of_compiler op) arg1_m arg2_m ty1_m ty2_m b body Hty1 Hty2
       Hwf1 Hwf2 Hprove) as H.
  destruct op; exact H.
Qed.

Theorem simplify_phys_equal_correct : simplify_phys_equal_correct_statement.
Proof.
  intros R HM HA HE op dacc term dbg arg1 arg1_ty arg2 arg2_ty x tenv arg1_m
    ty1_m arg2_m ty2_m Hin Hty1 Hty2 Hwf1 Hwf2 Hpoison
    Hnot_bottom Hfresh.
  destruct Hin as (Hacc & _ & Ht1 & _ & Ht2 & a1 & a2 & dbg0 & Hterm & _ & _).
  unfold SimplifyPort.Simplify_binary_primitive.simplify_phys_equal.
  m_with (typing_env_of_accumulator R HA dacc tenv Hacc) as te Hte.
  m_assoc. m_any denv. m_any machine_width.
  m_with
    (prover_phys_equal R HE te arg1_ty arg2_ty tenv ty1_m ty2_m Hte Ht1 Ht2
       Hwf1 Hwf2 Hpoison)
    as answer Hanswer.
  destruct answer as [b | ].
  - (* Proved: the term becomes the constant of the answer. *)
    cbv zeta. m_any dacc'.
    m_with (make_bool_constant R HE machine_width
              match op with P.Eq_ => b | P.Neq_ => negb b end)
      as s Hs.
    m_with (make_simple R HM s) as named ->.
    m_weaken (make_result R HM (SimplifyPort.decl.Flambda.Simple s) false
                dacc')
      as r Hr.
    destruct r as [simplified | f]; [ | contradiction].
    destruct Hr as [_ Hnamed].
    destruct (SPR.simplified_named simplified) as [sn | ] eqn:Hsn;
      [ | contradiction].
    cbn [is_the_term] in Hnamed.
    eexists. split.
    + unfold result_reads. rewrite Hsn. cbv beta iota. rewrite Hnamed.
      eexists. split; [exact Hs | reflexivity].
    + exact (phys_equal_simple_correct tenv op arg1_m arg2_m ty1_m ty2_m b
               Hty1 Hty2 Hwf1 Hwf2 (Hanswer b eq_refl)).
  - (* Unknown: the term stays, with the type of the two booleans. *)
    m_assoc.
    m_with (type_any_naked_bool R HE machine_width) as bools Hbools.
    m_assoc.
    m_with Hbools as ty Hty.
    m_with (make_variable R HM dacc x ty tenv
              FlambdaTypeGrammar.any_naked_bool Hacc Hnot_bottom Hfresh Hty
              any_naked_bool_no_alias any_naked_bool_not_singleton)
      as dacc' (ty' & Hvar & Hty').
    m_weaken (make_result R HM term false dacc') as r Hr.
    destruct r as [simplified | f]; [ | contradiction].
    destruct Hr as [Hdacc Hnamed].
    destruct (SPR.simplified_named simplified) as [sn | ] eqn:Hsn;
      [ | contradiction].
    rewrite Hterm in Hnamed. cbn [is_the_term] in Hnamed.
    exists
      (Decides
         (FlambdaSimplifyPassSpec.Stays_with_type
            FlambdaTypeGrammar.any_naked_bool)).
    split; [ | exact (phys_equal_stays_correct tenv op arg1_m arg2_m)].
    unfold result_reads. rewrite Hsn. cbv beta iota. rewrite Hnamed, Hdacc.
    exists ty', FlambdaTypeGrammar.any_naked_bool.
    split; [exact Hvar | split; [exact Hty' | left]].
    split; [exact Hterm | reflexivity].
Qed.
