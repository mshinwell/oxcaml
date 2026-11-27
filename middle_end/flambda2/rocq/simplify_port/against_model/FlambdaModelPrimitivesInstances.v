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


(* CLOSED INSTANCES of the statements of eleven pairs of files of this
   folder that name the model only: the statements about a primitive
   of tagged immediates, about the type of an argument, and about a
   run (FlambdaModelIntArithOtherPrimitiveSpec.v,
   FlambdaModelIntArithTheseTypedSpec.v, FlambdaModelIsIntProvedSpec.v,
   FlambdaModelIntCompPossibleSpec.v, FlambdaModelUnsignedCompareSpec.v,
   FlambdaModelPrimitiveRunsSpec.v, FlambdaModelKindMismatchRunsSpec.v,
   FlambdaModelUnaryPrimitiveRunsSpec.v, FlambdaModelArgumentFitsSpec.v,
   FlambdaModelArgumentInTermsSpec.v, FlambdaModelResultTypesFitSpec.v).
   Of each statement that has a premise, arguments are written out of
   which ALL THE PREMISES ARE PROVED TOGETHER, so that its premises
   can hold together. That is what an instance shows. A fault planted
   in a statement (a premise taken away or changed) shows another
   thing, and less than that the premise is needed: that the proof
   written does not go through without it.

   THE ENVIRONMENT AND THE MACHINE. One environment serves: [tenv0],
   which is [example_env], the first example of the model's
   types/env/FlambdaTypingEnvExamplesSpec.v. It is an example of the
   model, patterned on a situation of Simplify; it is not an
   environment that the compiler has built. In it [p] is known to be
   the tagged immediate 7 or 8, [x] and [y] are aliases of [p], and
   [c] is a closure. Meets may be made in it, and the valuation
   [vars0], where [p] holds 7, satisfies it strictly: both are the
   theorem of FlambdaModelFitsWitnessSpec.v. So the instances have an
   argument whose type has two numbers ([x]), arguments that are not
   canonical ([x], [y]), an argument that may be no tagged immediate
   ([c]), and constants.

   WHAT AN INSTANCE IS. A lemma named after the theorem, with
   [_instance]: its proof applies the theorem to proofs of ALL its
   premises, which are lemmas before it or computations, and its
   statement is the conclusion of the theorem at the arguments
   written out. Where a theorem has several parts with a premise
   each, the instance has arguments for each part. Three points on it.
   An argument on which no premise bears is left general: the
   variable, the kind and the body of a [Let]; the primitive, the
   heap and the record of [prim_canonical_runs_instance]; the two
   values of [type_satisfied_in_valuation_instance]. Where the
   conclusion has a term that computation decides at the arguments
   (the boolean of a prover, the signs of two numbers, the kind of a
   type), the statement has what it comes to. And the conclusion of
   [is_int_proved_value_instance] is then an equation of one closed
   value with itself: what that instance shows is that the premises
   hold together, the run of the primitive among them
   ([is_int_of_x_runs]). Where the conclusion is about every state
   that satisfies the environment ([never_runs], [runs_as],
   [runs_typed], and the refinements under an environment), [vars0]
   is such a state ([env_satisfied]), and the last section says what
   three of the conclusions give of it.

   SIX STATEMENTS HAVE NO PREMISE, and no instance:
   [int_arith_prim_identities_statement], [int_comp_values_statement],
   [result_types_fit_statement], [this_const_fits_statement],
   [int_arith_tagged_any_runs_statement], and
   [runs_as_simple_statement], which is an equivalence.

   WHAT AN INSTANCE DOES NOT SHOW. That the compiler reaches the
   arguments written out: the environment is the model's example.
   That a premise is needed. Anything of other arguments: an instance
   is of the primitive and the arguments that it names. Nothing here
   is about Simplify.

   This file names the model and files of this folder that name the
   model only; it moves to the model with them. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaPrimitiveModel FlambdaPrimitiveSpec
  FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeWellFormedSpec FlambdaTypeMeaningSpec FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvKindedSpec FlambdaTypingEnvExamplesSpec
  FlambdaTypingEnvRefinementSpec FlambdaMeetSpec FlambdaProvers
  FlambdaProversSpec FlambdaSimplifyPrimitivesSpec
  FlambdaSimplifyPrimitivesProofs FlambdaSimplifyArithSpec.
From SimplifyPortAgainstModel Require Import
  FlambdaModelFitsWitnessSpec FlambdaModelFitsWitnessProofs
  FlambdaModelIntArithOtherPrimitiveSpec
  FlambdaModelIntArithOtherPrimitiveProofs
  FlambdaModelIntArithTheseTypedSpec FlambdaModelIntArithTheseTypedProofs
  FlambdaModelIsIntProvedSpec FlambdaModelIsIntProvedProofs
  FlambdaModelIntCompPossibleSpec FlambdaModelIntCompPossibleProofs
  FlambdaModelUnsignedCompareSpec FlambdaModelUnsignedCompareProofs
  FlambdaModelPrimitiveRunsSpec FlambdaModelPrimitiveRunsProofs
  FlambdaModelKindMismatchRunsSpec FlambdaModelKindMismatchRunsProofs
  FlambdaModelUnaryPrimitiveRunsSpec FlambdaModelUnaryPrimitiveRunsProofs
  FlambdaModelArgumentFitsSpec FlambdaModelArgumentFitsProofs
  FlambdaModelArgumentInTermsSpec FlambdaModelArgumentInTermsProofs
  FlambdaModelResultTypesFitSpec FlambdaModelResultTypesFitProofs.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The environment, the machine, the arguments                              *)
(* ======================================================================== *)

(* [example_env] answers [Some] of an environment ([env_built]); the
   other case is not reached. *)
Definition tenv0 : Typing_env.t :=
  match example_env with
  | Some tenv => tenv
  | None => Typing_env.create
  end.

Definition vars0 : env := example_vars (tagged 7) (tagged 7).

Definition arg_p : simple := Var example_p.
Definition arg_x : simple := Var example_x.
Definition arg_y : simple := Var example_y.
Definition arg_c : simple := Var example_c.
Definition const_of (i : Z) : simple := Const (Tagged_immediate i).

Definition ty_p : flambda_type := alias_type_of Value arg_p.
Definition ty_c : flambda_type := alias_type_of Value arg_c.
Definition ty_const (i : Z) : flambda_type := alias_type_of Value (const_of i).

Lemma env_built : example_env = Some tenv0.
Proof. vm_compute. reflexivity. Qed.

Lemma env_fits : typing_env_fits tenv0.
Proof.
  destruct example_env_fits as [tenv [Hbuilt [Hfits _]]].
  rewrite env_built in Hbuilt. injection Hbuilt as <-. exact Hfits.
Qed.

Lemma env_satisfied : env_satisfies_strictly tenv0 empty_static_env vars0.
Proof.
  destruct example_env_fits as [tenv [Hbuilt [_ [_ [Hsat _]]]]].
  rewrite env_built in Hbuilt. injection Hbuilt as <-. exact Hsat.
Qed.

Lemma env_well_formed : typing_env_well_formed tenv0 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma type_of_x : argument_type tenv0 arg_x ty_p.
Proof.
  split; [ vm_compute; reflexivity | ].
  exists arg_p. vm_compute. reflexivity.
Qed.

Lemma type_of_y : argument_type tenv0 arg_y ty_p.
Proof.
  split; [ vm_compute; reflexivity | ].
  exists arg_p. vm_compute. reflexivity.
Qed.

Lemma type_of_c : argument_type tenv0 arg_c ty_c.
Proof.
  split; [ vm_compute; reflexivity | ].
  exists arg_c. vm_compute. reflexivity.
Qed.

Lemma type_of_const (i : Z) : argument_type tenv0 (const_of i) (ty_const i).
Proof.
  split; [ reflexivity | ].
  exists (const_of i). reflexivity.
Qed.

Lemma canonical_of_x : canonical_in_terms tenv0 arg_x arg_p.
Proof.
  split; [ vm_compute; reflexivity | ].
  exists ty_p. vm_compute. reflexivity.
Qed.

Lemma canonical_of_y : canonical_in_terms tenv0 arg_y arg_p.
Proof.
  split; [ vm_compute; reflexivity | ].
  exists ty_p. vm_compute. reflexivity.
Qed.

Lemma typed_x : argument_typed tenv0 arg_x ty_p.
Proof. exact (argument_typed_argument tenv0 arg_x ty_p type_of_x). Qed.

Lemma typed_p : argument_typed tenv0 arg_p ty_p.
Proof.
  exact (argument_typed_canonical tenv0 arg_x arg_p ty_p type_of_x
           canonical_of_x).
Qed.

Lemma typed_c : argument_typed tenv0 arg_c ty_c.
Proof. exact (argument_typed_argument tenv0 arg_c ty_c type_of_c). Qed.

Lemma typed_const (i : Z) : argument_typed tenv0 (const_of i) (ty_const i).
Proof. exact (argument_typed_argument tenv0 _ _ (type_of_const i)). Qed.

Lemma input_p : well_formed_input tenv0 ty_p.
Proof. apply well_formed_input_b_sound. vm_compute. reflexivity. Qed.

Lemma input_c : well_formed_input tenv0 ty_c.
Proof. apply well_formed_input_b_sound. vm_compute. reflexivity. Qed.

Lemma input_const (i : Z) : well_formed_input tenv0 (ty_const i).
Proof.
  apply well_formed_input_b_sound. unfold well_formed_input_b.
  apply andb_true_iff. split; [ vm_compute; reflexivity | reflexivity ].
Qed.

(* The numbers that the arguments may be. *)
Lemma numbers_of_p (i : Z) :
  possible_tagged_immediate tenv0 ty_p i -> i = 7 ∨ i = 8.
Proof.
  intros [_ Hi].
  replace (Provers.meet_equals_tagged_immediates tenv0 ty_p)
    with (Some (Meet_shortcut.Known_result [7; 8])) in Hi
    by (vm_compute; reflexivity).
  destruct Hi as [<- | [<- | []]]; [ left | right ]; reflexivity.
Qed.

Lemma numbers_of_c (i : Z) : possible_tagged_immediate tenv0 ty_c i -> False.
Proof.
  intros [_ Hi].
  replace (Provers.meet_equals_tagged_immediates tenv0 ty_c)
    with (Some (@Meet_shortcut.Invalid (list Z))) in Hi
    by (vm_compute; reflexivity).
  exact Hi.
Qed.

Lemma number_of_0 (i : Z) :
  possible_tagged_immediate tenv0 (ty_const 0) i -> i = 0.
Proof.
  intros [_ Hi].
  replace (Provers.meet_equals_tagged_immediates tenv0 (ty_const 0))
    with (Some (Meet_shortcut.Known_result [0])) in Hi
    by (vm_compute; reflexivity).
  destruct Hi as [<- | []]. reflexivity.
Qed.

Lemma number_of_1 (i : Z) :
  possible_tagged_immediate tenv0 (ty_const 1) i -> i = 1.
Proof.
  intros [_ Hi].
  replace (Provers.meet_equals_tagged_immediates tenv0 (ty_const 1))
    with (Some (Meet_shortcut.Known_result [1])) in Hi
    by (vm_compute; reflexivity).
  destruct Hi as [<- | []]. reflexivity.
Qed.

Lemma number_of_minus_1 (i : Z) :
  possible_tagged_immediate tenv0 (ty_const (-1)) i -> i = -1.
Proof.
  intros [_ Hi].
  replace (Provers.meet_equals_tagged_immediates tenv0 (ty_const (-1)))
    with (Some (Meet_shortcut.Known_result [-1])) in Hi
    by (vm_compute; reflexivity).
  destruct Hi as [<- | []]. reflexivity.
Qed.

Lemma number_of_100 (i : Z) :
  possible_tagged_immediate tenv0 (ty_const 100) i -> i = 100.
Proof.
  intros [_ Hi].
  replace (Provers.meet_equals_tagged_immediates tenv0 (ty_const 100))
    with (Some (Meet_shortcut.Known_result [100])) in Hi
    by (vm_compute; reflexivity).
  destruct Hi as [<- | []]. reflexivity.
Qed.

(* ======================================================================== *)
(* FlambdaModelIntArithOtherPrimitiveSpec.v                                 *)
(* ======================================================================== *)

Definition tagged_arith (op : binary_int_arith_op) (a b : simple) : named :=
  Prim (Binary (Int_arith Standard_tagged_immediate op)) [a; b].

(* [let_int_arith_tagged_prim_statement], its four parts: minus one
   times [x] and [x] times minus one are the negation of [x]; minus one
   xor [x] and [x] xor minus one are the complement of [x]. *)
Lemma let_int_arith_tagged_prim_instance (x : variable)
    (declared : flambda_kind) (body : expr) :
  expr_refines_under tenv0
    (Let x declared (tagged_arith Mul (const_of (-1)) arg_x) body)
    (Let x declared (negation_of arg_x) body)
  ∧ expr_refines_under tenv0
      (Let x declared (tagged_arith Mul arg_x (const_of (-1))) body)
      (Let x declared (negation_of arg_x) body)
  ∧ expr_refines_under tenv0
      (Let x declared (tagged_arith Xor (const_of (-1)) arg_x) body)
      (Let x declared (complement_of arg_x) body)
  ∧ expr_refines_under tenv0
      (Let x declared (tagged_arith Xor arg_x (const_of (-1))) body)
      (Let x declared (complement_of arg_x) body).
Proof.
  split; [ | split; [ | split ] ].
  - apply (let_int_arith_tagged_prim tenv0 x declared Mul (const_of (-1)) arg_x
             (ty_const (-1)) ty_p body (type_of_const (-1)) type_of_x
             (input_const (-1)) input_p).
    intros i1 i2 H1 H2. apply number_of_minus_1 in H1. subst i1.
    destruct (numbers_of_p i2 H2) as [-> | ->]; vm_compute; intros r' H;
      exact H.
  - apply (let_int_arith_tagged_prim tenv0 x declared Mul arg_x (const_of (-1))
             ty_p (ty_const (-1)) body type_of_x (type_of_const (-1)) input_p
             (input_const (-1))).
    intros i1 i2 H1 H2. apply number_of_minus_1 in H2. subst i2.
    destruct (numbers_of_p i1 H1) as [-> | ->]; vm_compute; intros r' H;
      exact H.
  - apply (let_int_arith_tagged_prim tenv0 x declared Xor (const_of (-1)) arg_x
             (ty_const (-1)) ty_p body (type_of_const (-1)) type_of_x
             (input_const (-1)) input_p).
    intros i1 i2 H1 H2. apply number_of_minus_1 in H1. subst i1.
    destruct (numbers_of_p i2 H2) as [-> | ->]; vm_compute;
      intros r' [= <-]; reflexivity.
  - apply (let_int_arith_tagged_prim tenv0 x declared Xor arg_x (const_of (-1))
             ty_p (ty_const (-1)) body type_of_x (type_of_const (-1)) input_p
             (input_const (-1))).
    intros i1 i2 H1 H2. apply number_of_minus_1 in H2. subst i2.
    destruct (numbers_of_p i1 H1) as [-> | ->]; vm_compute;
      intros r' [= <-]; reflexivity.
Qed.

(* ======================================================================== *)
(* FlambdaModelIntArithTheseTypedSpec.v                                     *)
(* ======================================================================== *)

Lemma sums_of_p (i1 i2 r : Z) :
  possible_tagged_immediate tenv0 ty_p i1 ->
  possible_tagged_immediate tenv0 ty_p i2 ->
  eval_int_arith tagged_width Add i1 i2 = Some r ->
  r ∈ [14; 15; 16].
Proof.
  intros H1 H2.
  destruct (numbers_of_p i1 H1) as [-> | ->];
    destruct (numbers_of_p i2 H2) as [-> | ->]; vm_compute;
    intros [= <-]; tauto.
Qed.

(* [int_arith_tagged_these_typed_statement]: [x + x], which the machine
   runs to 14, has the type of the tagged immediates 14, 15 and 16. *)
Lemma int_arith_tagged_these_typed_instance :
  type_satisfied empty_static_env vars0 (tagged 14)
    (these_tagged_immediates [14; 15; 16]).
Proof.
  apply (int_arith_tagged_these_typed tenv0 Add arg_x arg_x ty_p ty_p
           [14; 15; 16] type_of_x type_of_x input_p input_p sums_of_p
           empty_static_env empty_heap empty_heap no_reads no_reads vars0
           (tagged 14) env_satisfied).
  vm_compute. reflexivity.
Qed.

(* ======================================================================== *)
(* FlambdaModelIsIntProvedSpec.v                                            *)
(* ======================================================================== *)

Lemma is_int_of_p :
  Provers.prove_is_int tenv0 ty_p = Some (Proof_of_property.Proved true).
Proof. vm_compute. reflexivity. Qed.

Lemma is_int_of_x_runs :
  exec_named empty_static_env empty_heap no_reads vars0
    (Prim (Unary (Is_int false)) [arg_x])
  = Some (Value_const (Naked_immediate 1), empty_heap, no_reads).
Proof. vm_compute. reflexivity. Qed.

(* [is_int_proved_value_statement] and [is_int_proved_typed_statement]:
   [Is_int] of [x], which the prover proves to be a tagged immediate.
   The value of the run is the naked immediate 1; the conclusion of
   the first, at that value, is an equation of it with itself. *)
Lemma is_int_proved_value_instance :
  Value_const (Naked_immediate 1) = Value_const (Naked_immediate 1).
Proof.
  exact (is_int_proved_value tenv0 arg_x ty_p true type_of_x is_int_of_p
           empty_static_env empty_heap empty_heap no_reads no_reads vars0
           (Value_const (Naked_immediate 1)) env_satisfied is_int_of_x_runs).
Qed.

Lemma is_int_proved_typed_instance :
  type_satisfied empty_static_env vars0 (Value_const (Naked_immediate 1))
    (this_naked_immediate 1).
Proof.
  exact (is_int_proved_typed tenv0 arg_x ty_p true type_of_x is_int_of_p
           empty_static_env empty_heap empty_heap no_reads no_reads vars0
           (Value_const (Naked_immediate 1)) env_satisfied is_int_of_x_runs).
Qed.

(* ======================================================================== *)
(* FlambdaModelIntCompPossibleSpec.v                                        *)
(* ======================================================================== *)

Definition tagged_comp (behaviour : int_comparison_behaviour) (a b : simple)
    : named :=
  Prim (Binary (Int_comp Standard_tagged_immediate behaviour)) [a; b].

Definition less_than : int_comparison_behaviour :=
  Yielding_bool (Int_lt Signed).
Definition compare_signed : int_comparison_behaviour :=
  Yielding_int_like_compare_functions Signed.

(* [let_int_comp_tagged_none_statement]: the closure [c] may be no
   tagged immediate. *)
Lemma let_int_comp_tagged_none_instance (x : variable)
    (declared : flambda_kind) (body : expr) :
  expr_equivalent_under tenv0
    (Let x declared (tagged_comp less_than arg_c arg_x) body) Invalid.
Proof.
  apply (let_int_comp_tagged_none tenv0 less_than arg_c arg_x ty_c ty_p
           type_of_c type_of_x input_c input_p).
  intros i1 i2 H1 _. exact (numbers_of_c i1 H1).
Qed.

Lemma p_below_100 (i1 i2 : Z) :
  possible_tagged_immediate tenv0 ty_p i1 ->
  possible_tagged_immediate tenv0 (ty_const 100) i2 ->
  eval_int_comp tagged_width less_than i1 i2 = 1.
Proof.
  intros H1 H2. apply number_of_100 in H2. subst i2.
  destruct (numbers_of_p i1 H1) as [-> | ->]; vm_compute; reflexivity.
Qed.

(* [let_int_comp_tagged_one_statement]: [x < 100] is 1. *)
Lemma let_int_comp_tagged_one_instance (x : variable)
    (declared : flambda_kind) (body : expr) :
  expr_refines_under tenv0
    (Let x declared (tagged_comp less_than arg_x (const_of 100)) body)
    (Let x declared (Simple (Const (Naked_immediate 1))) body).
Proof.
  exact (let_int_comp_tagged_one tenv0 less_than arg_x (const_of 100) ty_p
           (ty_const 100) 1 type_of_x (type_of_const 100) input_p
           (input_const 100) p_below_100 x declared body).
Qed.

Lemma compare_of_p (i1 i2 : Z) :
  possible_tagged_immediate tenv0 ty_p i1 ->
  possible_tagged_immediate tenv0 ty_p i2 ->
  eval_int_comp tagged_width compare_signed i1 i2 ∈ [-1; 0; 1].
Proof.
  intros H1 H2.
  destruct (numbers_of_p i1 H1) as [-> | ->];
    destruct (numbers_of_p i2 H2) as [-> | ->]; vm_compute; tauto.
Qed.

(* [int_comp_tagged_these_typed_statement]: the comparison of [x] with
   [y], which the machine runs to 0. *)
Lemma int_comp_tagged_these_typed_instance :
  type_satisfied empty_static_env vars0 (Value_const (Naked_immediate 0))
    (these_naked_immediates [-1; 0; 1]).
Proof.
  apply (int_comp_tagged_these_typed tenv0 compare_signed arg_x arg_y ty_p ty_p
           [-1; 0; 1] type_of_x type_of_y input_p input_p compare_of_p
           empty_static_env empty_heap empty_heap no_reads no_reads vars0
           (Value_const (Naked_immediate 0)) env_satisfied).
  vm_compute. reflexivity.
Qed.

(* ======================================================================== *)
(* FlambdaModelUnsignedCompareSpec.v                                        *)
(* ======================================================================== *)

(* [unsigned_compare_by_signs_statement], at minus one and one. *)
Lemma unsigned_compare_by_signs_instance :
  eval_int_comp tagged_width (Yielding_int_like_compare_functions Unsigned)
    (-1) 1
  = 1.
Proof.
  rewrite (unsigned_compare_by_signs (-1) 1);
    [ reflexivity | vm_compute; reflexivity | vm_compute; reflexivity ].
Qed.

(* ======================================================================== *)
(* FlambdaModelKindMismatchRunsSpec.v                                       *)
(* ======================================================================== *)

(* [kind_mismatch_never_runs_statement]: the addition of naked
   immediates, of two arguments of the kind of values. *)
Lemma kind_mismatch_never_runs_instance :
  never_runs tenv0
    (Prim (Binary (Int_arith Standard_naked_immediate Add)) [arg_x; arg_x]).
Proof.
  apply (kind_mismatch_never_runs tenv0
           (Binary (Int_arith Standard_naked_immediate Add)) [arg_x; arg_x]
           [ty_p; ty_p]).
  - intros q. discriminate.
  - repeat constructor; exact typed_x.
  - vm_compute. reflexivity.
Qed.

(* ======================================================================== *)
(* FlambdaModelUnaryPrimitiveRunsSpec.v                                     *)
(* ======================================================================== *)

(* [get_tag_of_immediate_runs_statement]: [Get_tag] of [x]. *)
Lemma get_tag_of_immediate_runs_instance :
  never_runs tenv0 (Prim (Unary Get_tag) [arg_x]).
Proof.
  exact (get_tag_of_immediate_runs tenv0 arg_x ty_p typed_x is_int_of_p).
Qed.

(* ======================================================================== *)
(* FlambdaModelArgumentFitsSpec.v                                           *)
(* ======================================================================== *)

Lemma env_aliases_kinded : aliases_kinded tenv0.
Proof. exact (proj2 (typing_env_fits_kinded tenv0 env_fits)). Qed.

(* [argument_typed_kinded_statement], [typing_env_fits_kinded_statement]
   and [argument_typed_fits_statement], of [x]. *)
Lemma argument_typed_kinded_instance :
  simple_of_kind tenv0 arg_x Value
  ∧ type_fits tenv0 ty_p
  ∧ type_fits tenv0 (alias_type_of Value arg_x).
Proof.
  exact (argument_typed_kinded tenv0 arg_x ty_p env_well_formed
           env_aliases_kinded typed_x).
Qed.

Lemma typing_env_fits_kinded_instance :
  typing_env_well_formed tenv0 = true ∧ aliases_kinded tenv0.
Proof. exact (typing_env_fits_kinded tenv0 env_fits). Qed.

Lemma argument_typed_fits_instance :
  simple_of_kind tenv0 arg_x Value
  ∧ type_fits tenv0 ty_p
  ∧ type_fits tenv0 (alias_type_of Value arg_x).
Proof. exact (argument_typed_fits tenv0 arg_x ty_p env_fits typed_x). Qed.

(* ======================================================================== *)
(* FlambdaModelArgumentInTermsSpec.v                                        *)
(* ======================================================================== *)

Lemma canonical_may_occur_instance :
  Typing_env.mem_simple (Some Name_mode.normal) tenv0 arg_p = true.
Proof.
  exact (canonical_may_occur tenv0 arg_x arg_p env_well_formed canonical_of_x).
Qed.

Lemma argument_typed_may_occur_instance :
  Typing_env.mem_simple (Some Name_mode.normal) tenv0 arg_p = true.
Proof.
  exact (argument_typed_may_occur tenv0 arg_p ty_p env_well_formed typed_p).
Qed.

Lemma argument_typed_fits_may_occur_instance :
  Typing_env.mem_simple (Some Name_mode.normal) tenv0 arg_p = true.
Proof.
  exact (argument_typed_fits_may_occur tenv0 arg_p ty_p env_fits typed_p).
Qed.

Lemma p_in_alias_of_p :
  example_p ∈ free_variables (alias_type_of Value arg_p).
Proof. vm_compute. tauto. Qed.

Lemma argument_typed_alias_in_scope_instance :
  in_scope_in_terms tenv0 example_p.
Proof.
  exact (argument_typed_alias_in_scope tenv0 arg_p ty_p Value example_p typed_p
           p_in_alias_of_p).
Qed.

Lemma argument_typed_type_in_scope_instance : in_scope_in_terms tenv0 example_p.
Proof.
  exact (argument_typed_type_in_scope tenv0 arg_x ty_p example_p typed_x
           p_in_alias_of_p).
Qed.

(* ======================================================================== *)
(* FlambdaModelPrimitiveRunsSpec.v                                          *)
(* ======================================================================== *)

(* [int_arith_tagged_runs_statement], its four parts: [x] times zero
   runs as zero; one times [x] and [x] times one run as [x]; [x]
   divided by zero has no value. *)
Lemma int_arith_tagged_runs_instance :
  runs_as tenv0 (tagged_arith Mul arg_x (const_of 0)) (Simple (const_of 0))
  ∧ runs_as tenv0 (tagged_arith Mul (const_of 1) arg_x) (Simple arg_x)
  ∧ runs_as tenv0 (tagged_arith Mul arg_x (const_of 1)) (Simple arg_x)
  ∧ never_runs tenv0 (tagged_arith (Div Signed) arg_x (const_of 0)).
Proof.
  split; [ | split; [ | split ] ].
  - apply (int_arith_tagged_runs tenv0 Mul arg_x (const_of 0) ty_p (ty_const 0)
             typed_x (typed_const 0) input_p (input_const 0)).
    intros i1 i2 H1 H2. apply number_of_0 in H2. subst i2.
    destruct (numbers_of_p i1 H1) as [-> | ->]; vm_compute;
      intros r' [= <-]; reflexivity.
  - apply (int_arith_tagged_runs tenv0 Mul (const_of 1) arg_x (ty_const 1) ty_p
             (typed_const 1) typed_x (input_const 1) input_p).
    intros i1 i2 H1 H2. apply number_of_1 in H1. subst i1.
    destruct (numbers_of_p i2 H2) as [-> | ->]; vm_compute;
      intros r' [= <-]; reflexivity.
  - apply (int_arith_tagged_runs tenv0 Mul arg_x (const_of 1) ty_p (ty_const 1)
             typed_x (typed_const 1) input_p (input_const 1)).
    intros i1 i2 H1 H2. apply number_of_1 in H2. subst i2.
    destruct (numbers_of_p i1 H1) as [-> | ->]; vm_compute;
      intros r' [= <-]; reflexivity.
  - apply (int_arith_tagged_runs tenv0 (Div Signed) arg_x (const_of 0) ty_p
             (ty_const 0) typed_x (typed_const 0) input_p (input_const 0)).
    intros i1 i2 H1 H2. apply number_of_0 in H2. subst i2.
    destruct (numbers_of_p i1 H1) as [-> | ->]; vm_compute; reflexivity.
Qed.

(* [never_runs_let_statement] and [runs_as_let_statement], at two of
   those. *)
Lemma never_runs_let_instance (x : variable) (declared : flambda_kind)
    (body : expr) :
  expr_equivalent_under tenv0
    (Let x declared (tagged_arith (Div Signed) arg_x (const_of 0)) body)
    Invalid.
Proof.
  exact (never_runs_let tenv0 x declared _ body
           (proj2 (proj2 (proj2 int_arith_tagged_runs_instance)))).
Qed.

Lemma runs_as_let_instance (x : variable) (declared : flambda_kind)
    (body : expr) :
  expr_refines_under tenv0
    (Let x declared (tagged_arith Mul arg_x (const_of 1)) body)
    (Let x declared (Simple arg_x) body).
Proof.
  exact (runs_as_let tenv0 x declared _ _ body
           (proj1 (proj2 (proj2 int_arith_tagged_runs_instance)))).
Qed.

(* [type_satisfied_in_valuation_statement]: the type of [x], under the
   variables of the machine and under those with one more bound. *)
Definition another : variable := 9%positive.

Lemma type_satisfied_in_valuation_instance (v w : value) :
  type_satisfied empty_static_env vars0 v ty_p
  <-> type_satisfied empty_static_env ((another, w) :: vars0) v ty_p.
Proof.
  apply (type_satisfied_in_valuation tenv0 empty_static_env vars0 vars0 another
           v w ty_p).
  - vm_compute. reflexivity.
  - intros y Hy. vm_compute in Hy. destruct Hy as [<- | []].
    exact argument_typed_alias_in_scope_instance.
  - intros y _. reflexivity.
Qed.

(* [argument_typed_argument_statement], [argument_typed_canonical_statement]
   and [argument_typed_well_formed_statement]. *)
Lemma argument_typed_argument_instance : argument_typed tenv0 arg_x ty_p.
Proof. exact (argument_typed_argument tenv0 arg_x ty_p type_of_x). Qed.

Lemma argument_typed_canonical_instance : argument_typed tenv0 arg_p ty_p.
Proof.
  exact (argument_typed_canonical tenv0 arg_x arg_p ty_p type_of_x
           canonical_of_x).
Qed.

Lemma argument_typed_well_formed_instance : type_well_formed ty_p = true.
Proof. exact (argument_typed_well_formed tenv0 arg_x ty_p typed_x). Qed.

(* [argument_typed_satisfied_statement]: the value of [x] in the
   machine. *)
Lemma argument_typed_satisfied_instance :
  ∃ valuation : env,
    typing_env_satisfied_strictly empty_static_env valuation tenv0
    ∧ agrees_in_terms tenv0 valuation vars0
    ∧ type_satisfied empty_static_env valuation (tagged 7) ty_p.
Proof.
  apply (argument_typed_satisfied tenv0 empty_static_env vars0 arg_x ty_p
           (tagged 7) env_satisfied typed_x).
  vm_compute. reflexivity.
Qed.

(* [prim_canonical_runs_statement]: a primitive of [x] and [y], and of
   their canonical element. *)
Lemma prim_canonical_runs_instance (p : prim) (hp : heap) (rd : read_record) :
  exec_named empty_static_env hp rd vars0 (Prim p [arg_p; arg_p])
  = exec_named empty_static_env hp rd vars0 (Prim p [arg_x; arg_y]).
Proof.
  apply (prim_canonical_runs tenv0 p [arg_x; arg_y] [arg_p; arg_p]);
    [ | exact env_satisfied ].
  apply Forall2_cons; [ exact canonical_of_x | ].
  apply Forall2_cons; [ exact canonical_of_y | apply Forall2_nil ].
Qed.

(* [int_arith_tagged_prim_runs_statement], its four parts. *)
Lemma int_arith_tagged_prim_runs_instance :
  runs_as tenv0 (tagged_arith Mul (const_of (-1)) arg_x) (negation_of arg_x)
  ∧ runs_as tenv0 (tagged_arith Mul arg_x (const_of (-1))) (negation_of arg_x)
  ∧ runs_as tenv0 (tagged_arith Xor (const_of (-1)) arg_x) (complement_of arg_x)
  ∧ runs_as tenv0 (tagged_arith Xor arg_x (const_of (-1)))
      (complement_of arg_x).
Proof.
  split; [ | split; [ | split ] ].
  - apply (int_arith_tagged_prim_runs tenv0 Mul (const_of (-1)) arg_x
             (ty_const (-1)) ty_p (typed_const (-1)) typed_x (input_const (-1))
             input_p).
    intros i1 i2 H1 H2. apply number_of_minus_1 in H1. subst i1.
    destruct (numbers_of_p i2 H2) as [-> | ->]; vm_compute; intros r' H;
      exact H.
  - apply (int_arith_tagged_prim_runs tenv0 Mul arg_x (const_of (-1)) ty_p
             (ty_const (-1)) typed_x (typed_const (-1)) input_p
             (input_const (-1))).
    intros i1 i2 H1 H2. apply number_of_minus_1 in H2. subst i2.
    destruct (numbers_of_p i1 H1) as [-> | ->]; vm_compute; intros r' H;
      exact H.
  - apply (int_arith_tagged_prim_runs tenv0 Xor (const_of (-1)) arg_x
             (ty_const (-1)) ty_p (typed_const (-1)) typed_x (input_const (-1))
             input_p).
    intros i1 i2 H1 H2. apply number_of_minus_1 in H1. subst i1.
    destruct (numbers_of_p i2 H2) as [-> | ->]; vm_compute;
      intros r' [= <-]; reflexivity.
  - apply (int_arith_tagged_prim_runs tenv0 Xor arg_x (const_of (-1)) ty_p
             (ty_const (-1)) typed_x (typed_const (-1)) input_p
             (input_const (-1))).
    intros i1 i2 H1 H2. apply number_of_minus_1 in H2. subst i2.
    destruct (numbers_of_p i1 H1) as [-> | ->]; vm_compute;
      intros r' [= <-]; reflexivity.
Qed.

(* [int_arith_tagged_these_runs_statement]: [x + x]. *)
Lemma int_arith_tagged_these_runs_instance :
  runs_typed tenv0 (tagged_arith Add arg_x arg_x)
    (these_tagged_immediates [14; 15; 16]).
Proof.
  exact (int_arith_tagged_these_runs tenv0 Add arg_x arg_x ty_p ty_p
           [14; 15; 16] typed_x typed_x input_p input_p sums_of_p).
Qed.

(* [int_comp_tagged_none_runs_statement], [int_comp_tagged_one_runs_statement]
   and [int_comp_tagged_these_runs_statement]. *)
Lemma int_comp_tagged_none_runs_instance :
  never_runs tenv0 (tagged_comp less_than arg_c arg_x).
Proof.
  apply (int_comp_tagged_none_runs tenv0 less_than arg_c arg_x ty_c ty_p typed_c
           typed_x input_c input_p).
  intros i1 i2 H1 _. exact (numbers_of_c i1 H1).
Qed.

Lemma int_comp_tagged_one_runs_instance :
  runs_as tenv0 (tagged_comp less_than arg_x (const_of 100))
    (Simple (Const (Naked_immediate 1))).
Proof.
  exact (int_comp_tagged_one_runs tenv0 less_than arg_x (const_of 100) ty_p
           (ty_const 100) 1 typed_x (typed_const 100) input_p (input_const 100)
           p_below_100).
Qed.

Lemma int_comp_tagged_these_runs_instance :
  runs_typed tenv0 (tagged_comp compare_signed arg_x arg_p)
    (these_naked_immediates [-1; 0; 1]).
Proof.
  exact (int_comp_tagged_these_runs tenv0 compare_signed arg_x arg_p ty_p ty_p
           [-1; 0; 1] typed_x typed_p input_p input_p compare_of_p).
Qed.

(* [phys_equal_runs_statement]: [x] and its canonical element are
   proved equal. *)
Lemma x_equals_p :
  Provers.prove_physical_equality tenv0 ty_p ty_p
  = Some (Proof_of_property.Proved true).
Proof. vm_compute. reflexivity. Qed.

Lemma phys_equal_runs_instance :
  runs_as tenv0 (Prim (Binary (Phys_equal Phys_eq)) [arg_x; arg_p])
    (Simple (Const (Naked_immediate 1)))
  ∧ runs_as tenv0 (Prim (Binary (Phys_equal Phys_neq)) [arg_x; arg_p])
      (Simple (Const (Naked_immediate 0))).
Proof.
  split.
  - exact (phys_equal_runs tenv0 Phys_eq arg_x arg_p ty_p ty_p true typed_x
             typed_p input_p input_p x_equals_p).
  - exact (phys_equal_runs tenv0 Phys_neq arg_x arg_p ty_p ty_p true typed_x
             typed_p input_p input_p x_equals_p).
Qed.

(* ======================================================================== *)
(* On the machine                                                           *)
(* ======================================================================== *)

(* What three of the instances say of the machine [vars0], which satisfies
   the environment: [x] times one runs to 7, as [x] does; [x] divided
   by zero and [Get_tag] of [x] have no value. *)
Lemma runs_as_on_the_machine :
  exec_named empty_static_env empty_heap no_reads vars0
    (tagged_arith Mul arg_x (const_of 1))
  = Some (tagged 7, empty_heap, no_reads)
  ∧ exec_named empty_static_env empty_heap no_reads vars0 (Simple arg_x)
    = Some (tagged 7, empty_heap, no_reads).
Proof.
  assert (Hrun :
    exec_named empty_static_env empty_heap no_reads vars0
      (tagged_arith Mul arg_x (const_of 1))
    = Some (tagged 7, empty_heap, no_reads))
    by (vm_compute; reflexivity).
  split; [ exact Hrun | ].
  exact (proj1 (proj2 (proj2 int_arith_tagged_runs_instance)) empty_static_env
           empty_heap empty_heap no_reads no_reads vars0 (tagged 7)
           env_satisfied Hrun).
Qed.

Lemma never_runs_on_the_machine :
  exec_named empty_static_env empty_heap no_reads vars0
    (tagged_arith (Div Signed) arg_x (const_of 0))
  = None
  ∧ exec_named empty_static_env empty_heap no_reads vars0
      (Prim (Unary Get_tag) [arg_x])
    = None.
Proof.
  split.
  - exact (proj2 (proj2 (proj2 int_arith_tagged_runs_instance)) empty_static_env
             empty_heap no_reads vars0 env_satisfied).
  - exact (get_tag_of_immediate_runs_instance empty_static_env empty_heap
             no_reads vars0 env_satisfied).
Qed.
