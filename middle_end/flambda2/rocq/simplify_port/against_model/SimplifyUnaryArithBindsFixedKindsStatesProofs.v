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

(* THE EIGHT BRIDGES OF SimplifyUnaryArithBindsFixedKindsStatesSpec.v,
   each a corollary: of the function, by [unary_arith_binds_states] and
   the landed [kind_of_int_or_float_int] (SimplifyUnaryKindsProofs.v);
   of each module, by its declared-kind instance
   ([int_arith_*_binds_states], SimplifyUnaryArithBindsFullStatesProofs.v)
   and the landed field of its kind, by [fixed_of_declared]. The kind of
   the model's unary arithmetic is the model's kind of its integer kind,
   by computation.

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From OxCamlFlambda2 Require Import FlambdaKindModel.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyUnaryArithBindsFullStatesProofs
  SimplifyUnaryArithBindsFixedKindsStatesSpec.
From SimplifyPortAgainstModel Require SimplifyUnaryKindsProofs.

(* The kind of the model's unary arithmetic of [kind_m]. *)
Lemma arith_u_kind (kind_m : standard_int) (op : P.unary_int_arith_op) :
  SimplifyUnaryBindsSpec.unary_kind (arith_u kind_m op)
  = kind_of_standard_int kind_m.
Proof. destruct kind_m, op; reflexivity. Qed.

Theorem unary_arith_binds_fixed : unary_arith_binds_fixed_statement.
Proof.
  intros starts Rs Xs Dn tnm nmr Vs kind_of HL HHa HHe HVs HTs HNK HD HE
    HNB cn cs is_empty map swap not_ kind prover these kind_m op dacc term
    arg arg_ty x good good' tenv x_m arg_m Hk u d HPK Hm.
  assert (E : kind_of_int_or_float kind
              = SimplifyUnaryBindsSpec.unary_kind u).
  { unfold u. rewrite arith_u_kind.
    exact (SimplifyUnaryKindsProofs.kind_of_int_or_float_int kind kind_m Hk).
  }
  rewrite <- E in Hm |- *.
  exact
    (unary_arith_binds_states starts Rs Xs Dn tnm nmr Vs kind_of HL HHa HHe
       HVs HTs HNK HD HE HNB cn cs is_empty map swap not_ kind prover these
       op dacc term arg arg_ty x good good' tenv x_m d HPK Hm).
Qed.

(* A DECLARED-KIND INSTANCE GIVES THE FIXED-KIND ONE where the declared
   kind reads as the fixed one. *)
Lemma fixed_of_declared (cs : dcode) (kind : K.Standard_int_or_float.t)
    (kind_m : standard_int)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
    (simplify :
       P.unary_int_arith_op -> DA.t -> Named.t -> Simple.t -> T.t ->
       Bound_var.t -> M SPR.t) :
  kind_of_int_or_float kind = kind_of_standard_int kind_m ->
  need_meet_binds_instance_states cs kind prover simplify ->
  need_meet_binds_fixed_states cs kind_m prover simplify.
Proof.
  intros Ek H starts Rs Xs Dn tnm nmr Vs kind_of HL HHa HHe HVs HTs HNK HD
    HE HNB op dacc term arg arg_ty x good good' tenv x_m arg_m u d Hm.
  assert (E : kind_of_int_or_float kind
              = SimplifyUnaryBindsSpec.unary_kind u)
    by (unfold u; rewrite arith_u_kind; exact Ek).
  rewrite <- E in Hm |- *.
  exact
    (H starts Rs Xs Dn tnm nmr Vs kind_of HL HHa HHe HVs HTs HNK HD HE HNB
       op dacc term arg arg_ty x good good' tenv x_m d Hm).
Qed.

Theorem int_arith_tagged_binds_fixed : int_arith_tagged_binds_fixed_statement.
Proof.
  intro Hk.
  apply
    (fixed_of_declared _
       NAI.For_tagged_immediates.standard_int_or_float_kind
       Standard_tagged_immediate _ _).
  - rewrite Hk. reflexivity.
  - exact int_arith_tagged_binds_states.
Qed.

Theorem int_arith_naked_imm_binds_fixed : int_arith_naked_imm_binds_fixed_statement.
Proof.
  intro Hk.
  apply
    (fixed_of_declared _
       NAI.For_naked_immediates.standard_int_or_float_kind
       Standard_naked_immediate _ _).
  - rewrite Hk. reflexivity.
  - exact int_arith_naked_imm_binds_states.
Qed.

Theorem int_arith_int8_binds_fixed : int_arith_int8_binds_fixed_statement.
Proof.
  intro Hk.
  apply
    (fixed_of_declared _
       NAI.For_int8s.standard_int_or_float_kind
       Standard_naked_int8 _ _).
  - rewrite Hk. reflexivity.
  - exact int_arith_int8_binds_states.
Qed.

Theorem int_arith_int16_binds_fixed : int_arith_int16_binds_fixed_statement.
Proof.
  intro Hk.
  apply
    (fixed_of_declared _
       NAI.For_int16s.standard_int_or_float_kind
       Standard_naked_int16 _ _).
  - rewrite Hk. reflexivity.
  - exact int_arith_int16_binds_states.
Qed.

Theorem int_arith_int32_binds_fixed : int_arith_int32_binds_fixed_statement.
Proof.
  intro Hk.
  apply
    (fixed_of_declared _
       NAI.For_int32s.standard_int_or_float_kind
       Standard_naked_int32 _ _).
  - rewrite Hk. reflexivity.
  - exact int_arith_int32_binds_states.
Qed.

Theorem int_arith_int64_binds_fixed : int_arith_int64_binds_fixed_statement.
Proof.
  intro Hk.
  apply
    (fixed_of_declared _
       NAI.For_int64s.standard_int_or_float_kind
       Standard_naked_int64 _ _).
  - rewrite Hk. reflexivity.
  - exact int_arith_int64_binds_states.
Qed.

Theorem int_arith_nativeint_binds_fixed : int_arith_nativeint_binds_fixed_statement.
Proof.
  intro Hk.
  apply
    (fixed_of_declared _
       NAI.For_nativeints.standard_int_or_float_kind
       Standard_naked_nativeint _ _).
  - rewrite Hk. reflexivity.
  - exact int_arith_nativeint_binds_states.
Qed.
