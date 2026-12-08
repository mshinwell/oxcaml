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


(* The proofs of the statements of FlambdaModelPrimitiveRunsSpec.v.
   Nothing here needs review but that each theorem has the statement
   of its name. This file names the model only, and two Proofs files
   that move to the model with it; it moves to the model with its Spec
   file. Nothing is assumed. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs FlambdaValueSpec FlambdaPrimitive
  FlambdaPrimitiveSpec FlambdaPrimitiveLawsProofs FlambdaHeapSpec
  FlambdaSemanticsSpec FlambdaSemanticsLawsProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeWellFormedSpec FlambdaTypeWellFormedProofs
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvProofs
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvOperationsProofs
  FlambdaTypingEnvExamplesSpec FlambdaTypingEnvRefinementSpec
  FlambdaTypingEnvRefinementProofs FlambdaProvers FlambdaProversSpec
  FlambdaProversProofs FlambdaSimplifyPrimitivesSpec
  FlambdaSimplifyPrimitivesProofs FlambdaSimplifyProjectionsProofs
  FlambdaSimplifyArithSpec FlambdaSimplifyArithProofs.
From SimplifyAgainstModel Require Import
  FlambdaModelIntArithOtherPrimitiveSpec
  FlambdaModelIntArithOtherPrimitiveProofs FlambdaModelIntCompPossibleProofs
  FlambdaModelPrimitiveRunsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* What is said of a run                                                    *)
(* ======================================================================== *)

(* The run of a [Simple]. *)
Lemma exec_named_simple (statics : static_env) (hp : heap)
    (rd : read_record) (vars : env) (s : simple) :
  exec_named statics hp rd vars (Simple s)
  = let* v := eval_simple vars s in
    Some (v, hp, rd).
Proof. reflexivity. Qed.

Lemma exec_named_simple_value (statics : static_env) (hp : heap)
    (rd : read_record) (vars : env) (s : simple) (v : value) :
  eval_simple vars s = Some v ->
  exec_named statics hp rd vars (Simple s) = Some (v, hp, rd).
Proof. intros Hv. rewrite exec_named_simple, Hv. reflexivity. Qed.

Theorem runs_as_simple : runs_as_simple_statement.
Proof.
  intros tenv d s. split.
  - intros Hruns statics hp hp' rd rd' vars v Hsat Hexec.
    pose proof (Hruns statics hp hp' rd rd' vars v Hsat Hexec) as Hsimple.
    rewrite exec_named_simple in Hsimple.
    destruct (eval_simple vars s) as [w | ]; [ | discriminate Hsimple ].
    injection Hsimple as -> -> ->. repeat split.
  - intros Hvalue statics hp hp' rd rd' vars v Hsat Hexec.
    destruct (Hvalue statics hp hp' rd rd' vars v Hsat Hexec)
      as (Hv & -> & ->).
    exact (exec_named_simple_value statics hp rd vars s v Hv).
Qed.

Theorem never_runs_let : never_runs_let_statement.
Proof.
  intros tenv x declared d body Hnever. apply let_invalid.
  exact Hnever.
Qed.

Theorem runs_as_let : runs_as_let_statement.
Proof.
  intros tenv x declared d d' body Hruns vars conts statics hp rd Hsat.
  apply let_refines_step_forward.
  - intros v hp' rd' Hexec.
    exact (Hruns statics hp hp' rd rd' vars v Hsat Hexec).
  - intros v hp' rd' _ _. apply refines_refl.
Qed.

Theorem type_satisfied_in_valuation : type_satisfied_in_valuation_statement.
Proof.
  intros tenv statics vars valuation x v w ty Hfresh Hfree Hagrees.
  apply type_satisfied_coincide. intros y Hin.
  pose proof (Hfree y Hin) as Hscope.
  transitivity (lookup y valuation);
    [ symmetry; exact (Hagrees y Hscope) | ].
  symmetry. apply lookup_other.
  exact (not_bound_not_in_scope tenv x y Hfresh Hscope).
Qed.

(* ======================================================================== *)
(* The type of an argument                                                  *)
(* ======================================================================== *)

Theorem argument_typed_argument : argument_typed_argument_statement.
Proof. intros tenv a ty Hty. exists a. split; [ exact Hty | left ]; easy. Qed.

Theorem argument_typed_canonical : argument_typed_canonical_statement.
Proof.
  intros tenv a canonical ty Hty Hcanonical. exists a.
  split; [ exact Hty | right; exact Hcanonical ].
Qed.

Theorem argument_typed_well_formed : argument_typed_well_formed_statement.
Proof.
  intros tenv arg ty [a [[_ [canonical Htype]] _]].
  destruct (type_simple_in_term_alias tenv _ a canonical ty Htype)
    as [kind ->].
  apply alias_type_of_well_formed.
Qed.

(* An argument so typed has the value of an argument of the type. *)
Lemma argument_typed_value (tenv : Typing_env.t) (statics : static_env)
    (vars : env) (arg : simple) (ty : flambda_type) :
  env_satisfies_strictly tenv statics vars ->
  argument_typed tenv arg ty ->
  ∃ a : simple,
    argument_type tenv a ty ∧ eval_simple vars arg = eval_simple vars a.
Proof.
  intros Hsat [a [Hty [Hsame | Hcanonical]]]; exists a;
    (split; [ exact Hty | ]); [ rewrite Hsame; reflexivity | ].
  exact (canonical_in_terms_sound tenv statics vars a arg Hsat Hcanonical).
Qed.

Theorem argument_typed_satisfied : argument_typed_satisfied_statement.
Proof.
  intros tenv statics vars arg ty v Hsat Hty Hv.
  destruct (argument_typed_value tenv statics vars arg ty Hsat Hty)
    as [a [Ha Hsame]].
  rewrite Hsame in Hv.
  exact (argument_type_satisfied tenv statics vars a ty v Hsat Ha Hv).
Qed.

(* ======================================================================== *)
(* The canonical elements of the arguments                                  *)
(* ======================================================================== *)

(* A primitive runs on the values of its arguments. *)
Lemma exec_named_prim_values (statics : static_env) (hp : heap)
    (rd : read_record) (vars : env) (p : prim) (args args' : list simple) :
  eval_simples vars args' = eval_simples vars args ->
  exec_named statics hp rd vars (Prim p args')
  = exec_named statics hp rd vars (Prim p args).
Proof. intros Hargs. rewrite !exec_named_prim, Hargs. reflexivity. Qed.

Theorem prim_canonical_runs : prim_canonical_runs_statement.
Proof.
  intros tenv p args args' Hargs statics hp rd vars Hsat.
  apply exec_named_prim_values.
  exact (canonical_in_terms_simples tenv statics vars args args' Hsat Hargs).
Qed.

(* A primitive of two arguments so typed runs as it runs on two
   arguments of the types, which have the same values. *)
Lemma binary_typed_run (tenv : Typing_env.t) (statics : static_env)
    (hp : heap) (rd : read_record) (vars : env) (p : prim)
    (arg1 arg2 : simple) (ty1 ty2 : flambda_type) :
  env_satisfies_strictly tenv statics vars ->
  argument_typed tenv arg1 ty1 ->
  argument_typed tenv arg2 ty2 ->
  ∃ a1 a2 : simple,
    argument_type tenv a1 ty1
    ∧ argument_type tenv a2 ty2
    ∧ eval_simple vars arg1 = eval_simple vars a1
    ∧ eval_simple vars arg2 = eval_simple vars a2
    ∧ exec_named statics hp rd vars (Prim p [arg1; arg2])
      = exec_named statics hp rd vars (Prim p [a1; a2]).
Proof.
  intros Hsat Hty1 Hty2.
  destruct (argument_typed_value tenv statics vars arg1 ty1 Hsat Hty1)
    as [a1 [Ha1 Hsame1]].
  destruct (argument_typed_value tenv statics vars arg2 ty2 Hsat Hty2)
    as [a2 [Ha2 Hsame2]].
  exists a1, a2. repeat (split; [ assumption | ]).
  apply exec_named_prim_values. simpl. rewrite Hsame1, Hsame2. reflexivity.
Qed.

(* ======================================================================== *)
(* The arithmetic of tagged immediates                                      *)
(* ======================================================================== *)

(* The arithmetic that runs was applied to two of the numbers that the
   arguments may be, its value is the tagged immediate of the result,
   and the heap and the record are as they came. *)
Lemma int_arith_tagged_run (tenv : Typing_env.t) (statics : static_env)
    (hp hp' : heap) (rd rd' : read_record) (vars : env)
    (op : binary_int_arith_op) (arg1 arg2 : simple) (ty1 ty2 : flambda_type)
    (v : value) :
  env_satisfies_strictly tenv statics vars ->
  argument_typed tenv arg1 ty1 ->
  argument_typed tenv arg2 ty2 ->
  well_formed_input tenv ty1 ->
  well_formed_input tenv ty2 ->
  exec_named statics hp rd vars
    (Prim (Binary (Int_arith Standard_tagged_immediate op)) [arg1; arg2])
  = Some (v, hp', rd') ->
  ∃ i1 i2 result : Z,
    possible_tagged_immediate tenv ty1 i1
    ∧ possible_tagged_immediate tenv ty2 i2
    ∧ eval_simple vars arg1 = Some (Value_const (Tagged_immediate i1))
    ∧ eval_simple vars arg2 = Some (Value_const (Tagged_immediate i2))
    ∧ eval_int_arith tagged_width op i1 i2 = Some result
    ∧ v = Value_const (Tagged_immediate result)
    ∧ hp' = hp
    ∧ rd' = rd.
Proof.
  intros Hsat Hty1 Hty2 Hwf1 Hwf2 Hexec.
  destruct (binary_typed_run tenv statics hp rd vars
              (Binary (Int_arith Standard_tagged_immediate op)) arg1 arg2
              ty1 ty2 Hsat Hty1 Hty2)
    as (a1 & a2 & Ha1 & Ha2 & Hsame1 & Hsame2 & Hrun).
  rewrite Hrun in Hexec.
  destruct (exec_named_pure statics hp hp' rd rd' vars
              (Prim (Binary (Int_arith Standard_tagged_immediate op))
                 [a1; a2])
              v eq_refl Hexec)
    as (Heval & -> & ->).
  destruct (int_arith_tagged_possible tenv statics vars op a1 a2 ty1 ty2 v
              Hsat Ha1 Ha2 Hwf1 Hwf2 Heval)
    as [i1 [i2 [result [Hi1 [Hi2 [Hv1 [Hv2 [Hop ->]]]]]]]].
  exists i1, i2, result. rewrite Hsame1, Hsame2.
  repeat (split; [ assumption | ]). repeat split.
Qed.

Theorem int_arith_tagged_runs : int_arith_tagged_runs_statement.
Proof.
  intros tenv op arg1 arg2 ty1 ty2 Hty1 Hty2 Hwf1 Hwf2 arith results.
  split; [ | split; [ | split ] ].
  - intros result Hresults statics hp hp' rd rd' vars v Hsat Hexec.
    destruct (int_arith_tagged_run tenv statics hp hp' rd rd' vars op arg1
                arg2 ty1 ty2 v Hsat Hty1 Hty2 Hwf1 Hwf2 Hexec)
      as (i1 & i2 & r & Hi1 & Hi2 & _ & _ & Hop & -> & -> & ->).
    rewrite (Hresults i1 i2 Hi1 Hi2 r Hop). reflexivity.
  - intros Hresults statics hp hp' rd rd' vars v Hsat Hexec.
    destruct (int_arith_tagged_run tenv statics hp hp' rd rd' vars op arg1
                arg2 ty1 ty2 v Hsat Hty1 Hty2 Hwf1 Hwf2 Hexec)
      as (i1 & i2 & r & Hi1 & Hi2 & _ & Hv2 & Hop & -> & -> & ->).
    rewrite (Hresults i1 i2 Hi1 Hi2 r Hop).
    exact (exec_named_simple_value statics hp rd vars arg2 _ Hv2).
  - intros Hresults statics hp hp' rd rd' vars v Hsat Hexec.
    destruct (int_arith_tagged_run tenv statics hp hp' rd rd' vars op arg1
                arg2 ty1 ty2 v Hsat Hty1 Hty2 Hwf1 Hwf2 Hexec)
      as (i1 & i2 & r & Hi1 & Hi2 & Hv1 & _ & Hop & -> & -> & ->).
    rewrite (Hresults i1 i2 Hi1 Hi2 r Hop).
    exact (exec_named_simple_value statics hp rd vars arg1 _ Hv1).
  - intros Hresults statics hp rd vars Hsat.
    destruct (exec_named statics hp rd vars arith) as [[[v hp'] rd'] | ]
      eqn:Hexec; [ exfalso | reflexivity ].
    destruct (int_arith_tagged_run tenv statics hp hp' rd rd' vars op arg1
                arg2 ty1 ty2 v Hsat Hty1 Hty2 Hwf1 Hwf2 Hexec)
      as (i1 & i2 & r & Hi1 & Hi2 & _ & _ & Hop & _).
    rewrite (Hresults i1 i2 Hi1 Hi2) in Hop. discriminate Hop.
Qed.

Theorem int_arith_tagged_prim_runs : int_arith_tagged_prim_runs_statement.
Proof.
  intros tenv op arg1 arg2 ty1 ty2 Hty1 Hty2 Hwf1 Hwf2 arith results.
  split; [ | split; [ | split ] ];
    intros Hresults statics hp hp' rd rd' vars v Hsat Hexec;
    destruct (int_arith_tagged_run tenv statics hp hp' rd rd' vars op arg1
                arg2 ty1 ty2 v Hsat Hty1 Hty2 Hwf1 Hwf2 Hexec)
      as (i1 & i2 & r & Hi1 & Hi2 & Hv1 & Hv2 & Hop & -> & -> & ->).
  - exact (exec_negation_of statics hp rd vars arg2 i2 r Hv2 (proj1 Hi2)
             (Hresults i1 i2 Hi1 Hi2 r Hop)).
  - exact (exec_negation_of statics hp rd vars arg1 i1 r Hv1 (proj1 Hi1)
             (Hresults i1 i2 Hi1 Hi2 r Hop)).
  - rewrite (Hresults i1 i2 Hi1 Hi2 r Hop).
    exact (exec_complement_of statics hp rd vars arg2 i2 Hv2 (proj1 Hi2)).
  - rewrite (Hresults i1 i2 Hi1 Hi2 r Hop).
    exact (exec_complement_of statics hp rd vars arg1 i1 Hv1 (proj1 Hi1)).
Qed.

Theorem int_arith_tagged_these_runs : int_arith_tagged_these_runs_statement.
Proof.
  intros tenv op arg1 arg2 ty1 ty2 results Hty1 Hty2 Hwf1 Hwf2 Hresults
    statics hp hp' rd rd' vars v Hsat Hexec.
  destruct (int_arith_tagged_run tenv statics hp hp' rd rd' vars op arg1
              arg2 ty1 ty2 v Hsat Hty1 Hty2 Hwf1 Hwf2 Hexec)
    as (i1 & i2 & r & Hi1 & Hi2 & _ & _ & Hop & -> & _).
  apply these_tagged_immediates_satisfied. exists r.
  split; [ reflexivity | exact (Hresults i1 i2 r Hi1 Hi2 Hop) ].
Qed.

Theorem int_arith_tagged_any_runs : int_arith_tagged_any_runs_statement.
Proof.
  intros tenv op arg1 arg2 statics hp hp' rd rd' vars v Hsat Hexec.
  destruct (exec_named_pure statics hp hp' rd rd' vars
              (Prim (Binary (Int_arith Standard_tagged_immediate op))
                 [arg1; arg2])
              v eq_refl Hexec)
    as (Heval & _ & _).
  rewrite eval_named_prim in Heval. simpl in Heval.
  destruct (eval_simple vars arg1) as [v1 | ]; [ | discriminate Heval ].
  destruct (eval_simple vars arg2) as [v2 | ]; [ | discriminate Heval ].
  change (eval_prim statics
            (Binary (Int_arith Standard_tagged_immediate op)) [v1; v2]
          = Some v) in Heval.
  destruct (int_arith_tagged_defined statics op v1 v2 v Heval)
    as [i1 [i2 [result [_ [_ [_ [_ [_ ->]]]]]]]].
  apply any_tagged_immediate_satisfied. exists result. reflexivity.
Qed.

(* ======================================================================== *)
(* A comparison of tagged immediates                                        *)
(* ======================================================================== *)

(* The comparison that runs was applied to two of the numbers that the
   arguments may be, its value is the naked immediate of the
   comparison, and the heap and the record are as they came. *)
Lemma int_comp_tagged_run (tenv : Typing_env.t) (statics : static_env)
    (hp hp' : heap) (rd rd' : read_record) (vars : env)
    (behaviour : int_comparison_behaviour) (arg1 arg2 : simple)
    (ty1 ty2 : flambda_type) (v : value) :
  env_satisfies_strictly tenv statics vars ->
  argument_typed tenv arg1 ty1 ->
  argument_typed tenv arg2 ty2 ->
  well_formed_input tenv ty1 ->
  well_formed_input tenv ty2 ->
  exec_named statics hp rd vars
    (Prim (Binary (Int_comp Standard_tagged_immediate behaviour))
       [arg1; arg2])
  = Some (v, hp', rd') ->
  ∃ i1 i2 : Z,
    possible_tagged_immediate tenv ty1 i1
    ∧ possible_tagged_immediate tenv ty2 i2
    ∧ v
      = Value_const
          (Naked_immediate (eval_int_comp tagged_width behaviour i1 i2))
    ∧ hp' = hp
    ∧ rd' = rd.
Proof.
  intros Hsat Hty1 Hty2 Hwf1 Hwf2 Hexec.
  destruct (binary_typed_run tenv statics hp rd vars
              (Binary (Int_comp Standard_tagged_immediate behaviour)) arg1
              arg2 ty1 ty2 Hsat Hty1 Hty2)
    as (a1 & a2 & Ha1 & Ha2 & _ & _ & Hrun).
  rewrite Hrun in Hexec.
  destruct (exec_named_pure statics hp hp' rd rd' vars
              (Prim (Binary (Int_comp Standard_tagged_immediate behaviour))
                 [a1; a2])
              v eq_refl Hexec)
    as (Heval & -> & ->).
  destruct (int_comp_tagged_possible tenv statics vars behaviour a1 a2 ty1
              ty2 v Hsat Ha1 Ha2 Hwf1 Hwf2 Heval)
    as [i1 [i2 [Hi1 [Hi2 ->]]]].
  exists i1, i2. split; [ exact Hi1 | ]. split; [ exact Hi2 | ].
  repeat split.
Qed.

Theorem int_comp_tagged_none_runs : int_comp_tagged_none_runs_statement.
Proof.
  intros tenv behaviour arg1 arg2 ty1 ty2 Hty1 Hty2 Hwf1 Hwf2 Hnone statics
    hp rd vars Hsat.
  match goal with
  | |- ?run = None =>
    destruct run as [[[v hp'] rd'] | ] eqn:Hexec; [ exfalso | reflexivity ]
  end.
  destruct (int_comp_tagged_run tenv statics hp hp' rd rd' vars behaviour
              arg1 arg2 ty1 ty2 v Hsat Hty1 Hty2 Hwf1 Hwf2 Hexec)
    as (i1 & i2 & Hi1 & Hi2 & _).
  exact (Hnone i1 i2 Hi1 Hi2).
Qed.

Theorem int_comp_tagged_one_runs : int_comp_tagged_one_runs_statement.
Proof.
  intros tenv behaviour arg1 arg2 ty1 ty2 c Hty1 Hty2 Hwf1 Hwf2 Hone statics
    hp hp' rd rd' vars v Hsat Hexec.
  destruct (int_comp_tagged_run tenv statics hp hp' rd rd' vars behaviour
              arg1 arg2 ty1 ty2 v Hsat Hty1 Hty2 Hwf1 Hwf2 Hexec)
    as (i1 & i2 & Hi1 & Hi2 & -> & -> & ->).
  rewrite (Hone i1 i2 Hi1 Hi2). reflexivity.
Qed.

Theorem int_comp_tagged_these_runs : int_comp_tagged_these_runs_statement.
Proof.
  intros tenv behaviour arg1 arg2 ty1 ty2 results Hty1 Hty2 Hwf1 Hwf2
    Hresults statics hp hp' rd rd' vars v Hsat Hexec.
  destruct (int_comp_tagged_run tenv statics hp hp' rd rd' vars behaviour
              arg1 arg2 ty1 ty2 v Hsat Hty1 Hty2 Hwf1 Hwf2 Hexec)
    as (i1 & i2 & Hi1 & Hi2 & -> & _).
  apply these_naked_immediates_satisfied.
  exists (eval_int_comp tagged_width behaviour i1 i2).
  split; [ reflexivity | exact (Hresults i1 i2 Hi1 Hi2) ].
Qed.

(* ======================================================================== *)
(* Physical equality                                                        *)
(* ======================================================================== *)

Theorem phys_equal_runs : phys_equal_runs_statement.
Proof.
  intros tenv op arg1 arg2 ty1 ty2 b Hty1 Hty2 Hwf1 Hwf2 Hprove result
    statics hp hp' rd rd' vars r Hsat Hexec.
  destruct (binary_typed_run tenv statics hp rd vars
              (Binary (Phys_equal op)) arg1 arg2 ty1 ty2 Hsat Hty1 Hty2)
    as (a1 & a2 & Ha1 & Ha2 & _ & _ & Hrun).
  rewrite Hrun in Hexec.
  destruct Hsat as [_ [valuation [Hsatisfied Hagrees]]].
  destruct (phys_equal_exec statics hp hp' rd rd' vars op a1 a2 r Hexec)
    as (v1 & v2 & Hv1 & Hv2 & -> & -> & Hvalue).
  pose proof (argument_type_in_valuation tenv statics valuation vars a1 ty1
                v1 Hsatisfied Hagrees Ha1 Hv1) as Htyped1.
  pose proof (argument_type_in_valuation tenv statics valuation vars a2 ty2
                v2 Hsatisfied Hagrees Ha2 Hv2) as Htyped2.
  assert (Hr : r = Value_const (Naked_immediate (if result then 1 else 0))).
  { rewrite <- naked_bool_const.
    destruct Hvalue as [Hprim | (same & Hsame & ->)].
    - exact (prove_physical_equality_phys_equal statics valuation tenv ty1
               ty2 b op v1 v2 r Hsatisfied Hwf1 Hwf2 Htyped1 Htyped2 Hprove
               Hprim).
    - (* One of the two is a location: the prover has said whether the
         two are one value, and that is what the comparison answers. *)
      pose proof (prove_physical_equality_sound statics valuation tenv ty1
                    ty2 b v1 v2 Hsatisfied Hwf1 Hwf2 Htyped1 Htyped2 Hprove)
        as Hb.
      destruct (eval_phys_equal_location_same statics v1 v2 same Hsame)
        as [Hto Hfrom].
      assert (Heq : same = b).
      { destruct b, same; try reflexivity.
        - exact (Hfrom Hb).
        - exfalso. exact (Hb (Hto eq_refl)). }
      rewrite Heq. reflexivity. }
  rewrite Hr. reflexivity.
Qed.
