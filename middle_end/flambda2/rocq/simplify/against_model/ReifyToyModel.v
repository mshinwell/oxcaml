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

(* THE MODEL'S SIDE OF THE TOY OF THE REIFICATION (the toy machine of
   SimplifyReifyBindsJointExample.v), in a file that requires no file
   of the states over codes: the descriptions of the constants of the
   toy ([descr]), the reading of each in the model, the two kinds, the
   model's environment of the toy ([tenv0]), and the facts of the
   model that the claims of the toy use.

   This file follows no file of the compiler. *)

From Stdlib Require Import List Arith ZArith Bool.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypeWellFormedSpec FlambdaTypeWellFormedProofs
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvKindedSpec FlambdaProversSpec FlambdaMeetSpec
  FlambdaMeetProofs FlambdaMeetEnvProofs FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec
  FlambdaModelReifyRunsSpec SimplifyReifyWitnessSpec
  SimplifyReifyWitnessProofs.
Import ListNotations.

Inductive descr : Type :=
| Tagged (n : nat)
| Naked (n : nat).

Definition descr_eqb (d1 d2 : descr) : bool :=
  match d1, d2 with
  | Tagged a, Tagged b => Nat.eqb a b
  | Naked a, Naked b => Nat.eqb a b
  | _, _ => false
  end.

Lemma descr_eqb_eq (d1 d2 : descr) : descr_eqb d1 d2 = true -> d1 = d2.
Proof.
  destruct d1, d2; cbn; try discriminate; intro H;
    apply Nat.eqb_eq in H; subst; reflexivity.
Qed.

(* The two kinds of the toy. *)
Definition kind_of_toy (k : bool) : flambda_kind :=
  if k then Value else Naked_number Kind_naked_immediate.

(* THE NUMBER THAT IS THE READING OF A DESCRIPTION: its own number, but
   0 for the number 9. So [Tagged 9] and [Tagged 0] are two descriptions,
   which a table gives two identifiers, and they read as ONE constant
   of the model: as two poisons of one kind made with different
   strings are two identifiers of the compiler and one poison of the
   model. *)
Definition num_of (n : nat) : Z := Z.of_nat (if Nat.eqb n 9 then 0 else n).

Arguments num_of : simpl never.

(* The model's constant and the model's type of a description, and its
   kind in the toy. *)
Definition const_of_descr (d : descr) : const :=
  match d with
  | Tagged n => Tagged_immediate (num_of n)
  | Naked n => Naked_immediate (num_of n)
  end.

Definition type_of_descr (d : descr) : flambda_type :=
  match d with
  | Tagged n => tag_immediate (this_naked_immediate (num_of n))
  | Naked n => this_naked_immediate (num_of n)
  end.

Definition descr_kind (d : descr) : bool :=
  match d with
  | Tagged _ => true
  | Naked _ => false
  end.

(* THE MODEL'S ENVIRONMENT OF THE TOY: that of the witness. *)
Definition tenv0 : Typing_env.t := env_after_the_sum.

Definition cr_toy (d : descr) (c : const) : Prop := c = const_of_descr d.

Lemma descr_eqb_refl (d : descr) : descr_eqb d d = true.
Proof. destruct d; cbn; apply Nat.eqb_refl. Qed.

(* The kinds agree. *)
Lemma kind_of_descr (d : descr) :
  FlambdaTypeGrammar.kind (type_of_descr d) = kind_of_toy (descr_kind d).
Proof. destruct d; reflexivity. Qed.

Lemma kind_of_const_descr (d : descr) :
  FlambdaTypeGrammar.kind (type_for_const (const_of_descr d))
  = kind_of_toy (descr_kind d).
Proof. destruct d; reflexivity. Qed.

Lemma kind_of_alias (k : bool) (s_m : simple) :
  FlambdaTypeGrammar.kind (alias_type_of (kind_of_toy k) s_m) = kind_of_toy k.
Proof. destruct k; reflexivity. Qed.

Lemma kind_of_bottom (k : bool) :
  FlambdaTypeGrammar.kind (bottom (kind_of_toy k)) = kind_of_toy k.
Proof. destruct k; reflexivity. Qed.

(* The constant of a description is the only value of its type. *)
Lemma only_the_constant (tenv : Typing_env.t) (d : descr) :
  only_value_of tenv (type_of_descr d) (Const (const_of_descr d)).
Proof.
  intros statics valuation v _ Hty. destruct d as [n | n]; cbn in *.
  - destruct (proj1 (tag_immediate_satisfied statics valuation v _) Hty)
      as (i & -> & Hi).
    pose proof
      (proj1
         (this_const_satisfied statics valuation _
            (Naked_immediate (num_of n)))
         Hi)
      as Heq.
    injection Heq as ->. reflexivity.
  - rewrite
      (proj1
         (this_const_satisfied statics valuation v
            (Naked_immediate (num_of n)))
         Hty).
    reflexivity.
Qed.

(* In a valuation that strictly satisfies [tenv], any value of the alias
   type is the value of [s_m]. *)
Lemma only_the_alias (tenv : Typing_env.t) (k : flambda_kind) (s_m : simple) :
  only_value_of tenv (alias_type_of k s_m) s_m.
Proof.
  intros statics valuation v _ Hty.
  exact (proj1 (proj1 (alias_satisfied statics valuation v k s_m) Hty)).
Qed.

(* The variable of the toy, in the model's environment. *)
Lemma variable_in_terms :
  Typing_env.mem_simple (Some Model_mode.normal) tenv0 (Var sum_variable)
  = true.
Proof. exact (proj1 (proj2 reify_conditions_hold)). Qed.

Lemma variable_of_kind : simple_of_kind tenv0 (Var sum_variable) Value.
Proof.
  exists type_of_seven. exact (proj1 reify_answer_in_the_instance).
Qed.

Lemma variable_found :
  Typing_env.find tenv0 (Name_var sum_variable) (Some Value)
  = Some type_of_seven.
Proof. exact (proj1 reify_answer_in_the_instance). Qed.

Lemma tenv0_fits : typing_env_fits tenv0.
Proof. exact (proj1 (proj2 (proj2 reify_conditions_hold))). Qed.

Lemma tenv0_types_well_formed : types_well_formed tenv0.
Proof. exact (proj1 (proj2 tenv0_fits)). Qed.
