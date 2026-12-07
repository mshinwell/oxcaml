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

(* Proofs of the statements of FlambdaForgetVersionsSpec.v. There is
   no statement here, and nothing here needs review.

   The comparison of FlambdaCompareAnyVersionProofs.v, which does not
   compare the older versions that code states and is sound for a
   refinement, accepts a term against the term with its older versions
   taken out, either way round. The two refinements give the
   equivalence. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaSemanticsLawsProofs FlambdaPrimitiveLawsProofs
  FlambdaSubkindOrderSpec FlambdaSubkindOrderProofs FlambdaCompareSpec
  FlambdaCompareProofs FlambdaCompareOrderSpec
  FlambdaCompareAnyVersionProofs FlambdaForgetVersionsSpec.
Import ListNotations.

Lemma code_metadata_says_any_forget (m : code_metadata) :
  code_metadata_says_any m (no_older_version m) = true
  /\ code_metadata_says_any (no_older_version m) m = true.
Proof.
  unfold code_metadata_says_any, no_older_version. simpl.
  rewrite !arity_eqb_refl, !params_say_at_least_refl, !eqb_reflx.
  split; reflexivity.
Qed.

Lemma handler_metadata_says_refl (m : handler_metadata) :
  handler_metadata_says_at_least m m = true.
Proof.
  apply handler_metadata_eqb_says_any, handler_metadata_eqb_refl.
Qed.

Lemma map_fst_forget (handlers : list (continuation * continuation_handler)) :
  map fst (map (fun '(k, h) => (k, forget_versions_handler h)) handlers)
  = map fst handlers.
Proof.
  induction handlers as [ | [k h] handlers IH]; simpl; [ reflexivity | ].
  rewrite IH. reflexivity.
Qed.

(* The term against the term with its older versions taken out. *)
Fixpoint says_forget (e : expr) :
  forall vm km : name_map,
    reflexive_map vm -> reflexive_map km ->
    expr_says_any vm km e (forget_versions e) = true
with handler_says_forget (h : continuation_handler) :
  forall vm km : name_map,
    reflexive_map vm -> reflexive_map km ->
    handler_says_any vm km h (forget_versions_handler h) = true
with binding_says_forget (binding : static_binding) :
  forall vm : name_map,
    reflexive_map vm ->
    binding_says_any vm binding (forget_versions_binding binding) = true
with code_says_forget (c : code) :
  code_says_any c (forget_versions_code c) = true.
Proof.
  - destruct e
      as [ x kind d body | bound_vars decls slots body | bindings body
         | k h body | handlers body | ap | ac | scrutinee arms | ];
      intros vm km Hvm Hkm; simpl.
    + rewrite kind_eqb_refl, named_eqb_refl by exact Hvm.
      apply says_forget; [ apply reflexive_map_cons, Hvm | exact Hkm ].
    + destruct (bind_names_refl bound_vars vm Hvm) as (vm' & -> & Hvm').
      rewrite names_eqb_refl, value_slots_eqb_refl by exact Hvm.
      apply says_forget; assumption.
    + rewrite (says_forget body vm km Hvm Hkm), andb_true_r.
      induction bindings as [ | binding bindings IH]; simpl; [ reflexivity | ].
      rewrite (binding_says_forget binding vm Hvm), IH. reflexivity.
    + rewrite (handler_says_forget h vm km Hvm Hkm).
      apply says_forget; [ exact Hvm | apply reflexive_map_cons, Hkm ].
    + rewrite map_fst_forget.
      destruct (combine_names_refl (map fst handlers) km Hkm)
        as (km' & -> & Hkm').
      rewrite (says_forget body vm km' Hvm Hkm'), andb_true_r.
      clear Hkm. induction handlers as [ | [k h] handlers IH]; simpl;
        [ reflexivity | ].
      rewrite (handler_says_forget h vm km' Hvm Hkm'), IH. reflexivity.
    + apply apply_eqb_refl; assumption.
    + apply apply_cont_eqb_refl; assumption.
    + rewrite simple_eqb_refl by exact Hvm. apply forall2b_refl. intros arm.
      rewrite Z.eqb_refl, apply_cont_eqb_refl; auto.
    + reflexivity.
  - destruct h as [params metadata handler]. intros vm km Hvm Hkm. simpl.
    destruct (bind_names_refl params vm Hvm) as (vm' & -> & Hvm').
    rewrite handler_metadata_says_refl. apply says_forget; assumption.
  - destruct binding as [id c | id | sym const]; intros vm Hvm; simpl.
    + rewrite Pos.eqb_refl, (code_says_forget c). reflexivity.
    + apply Pos.eqb_refl.
    + rewrite Pos.eqb_refl, static_const_eqb_refl; auto.
  - destruct c as [params my_closure ret exn metadata body]. simpl.
    destruct (bind_names_refl params [(my_closure, my_closure)]
                (reflexive_map_cons _ _ reflexive_map_nil))
      as (vm & -> & Hvm).
    rewrite (proj1 (code_metadata_says_any_forget metadata)).
    apply says_forget; [ exact Hvm | ].
    apply reflexive_map_cons, reflexive_map_cons, reflexive_map_nil.
Qed.

(* The term with its older versions taken out against the term. *)
Fixpoint forget_says (e : expr) :
  forall vm km : name_map,
    reflexive_map vm -> reflexive_map km ->
    expr_says_any vm km (forget_versions e) e = true
with forget_handler_says (h : continuation_handler) :
  forall vm km : name_map,
    reflexive_map vm -> reflexive_map km ->
    handler_says_any vm km (forget_versions_handler h) h = true
with forget_binding_says (binding : static_binding) :
  forall vm : name_map,
    reflexive_map vm ->
    binding_says_any vm (forget_versions_binding binding) binding = true
with forget_code_says (c : code) :
  code_says_any (forget_versions_code c) c = true.
Proof.
  - destruct e
      as [ x kind d body | bound_vars decls slots body | bindings body
         | k h body | handlers body | ap | ac | scrutinee arms | ];
      intros vm km Hvm Hkm; simpl.
    + rewrite kind_eqb_refl, named_eqb_refl by exact Hvm.
      apply forget_says; [ apply reflexive_map_cons, Hvm | exact Hkm ].
    + destruct (bind_names_refl bound_vars vm Hvm) as (vm' & -> & Hvm').
      rewrite names_eqb_refl, value_slots_eqb_refl by exact Hvm.
      apply forget_says; assumption.
    + rewrite (forget_says body vm km Hvm Hkm), andb_true_r.
      induction bindings as [ | binding bindings IH]; simpl; [ reflexivity | ].
      rewrite (forget_binding_says binding vm Hvm), IH. reflexivity.
    + rewrite (forget_handler_says h vm km Hvm Hkm).
      apply forget_says; [ exact Hvm | apply reflexive_map_cons, Hkm ].
    + rewrite map_fst_forget.
      destruct (combine_names_refl (map fst handlers) km Hkm)
        as (km' & -> & Hkm').
      rewrite (forget_says body vm km' Hvm Hkm'), andb_true_r.
      clear Hkm. induction handlers as [ | [k h] handlers IH]; simpl;
        [ reflexivity | ].
      rewrite (forget_handler_says h vm km' Hvm Hkm'), IH. reflexivity.
    + apply apply_eqb_refl; assumption.
    + apply apply_cont_eqb_refl; assumption.
    + rewrite simple_eqb_refl by exact Hvm. apply forall2b_refl. intros arm.
      rewrite Z.eqb_refl, apply_cont_eqb_refl; auto.
    + reflexivity.
  - destruct h as [params metadata handler]. intros vm km Hvm Hkm. simpl.
    destruct (bind_names_refl params vm Hvm) as (vm' & -> & Hvm').
    rewrite handler_metadata_says_refl. apply forget_says; assumption.
  - destruct binding as [id c | id | sym const]; intros vm Hvm; simpl.
    + rewrite Pos.eqb_refl, (forget_code_says c). reflexivity.
    + apply Pos.eqb_refl.
    + rewrite Pos.eqb_refl, static_const_eqb_refl; auto.
  - destruct c as [params my_closure ret exn metadata body]. simpl.
    destruct (bind_names_refl params [(my_closure, my_closure)]
                (reflexive_map_cons _ _ reflexive_map_nil))
      as (vm & -> & Hvm).
    rewrite (proj2 (code_metadata_says_any_forget metadata)).
    apply forget_says; [ exact Hvm | ].
    apply reflexive_map_cons, reflexive_map_cons, reflexive_map_nil.
Qed.

Theorem forget_versions_equivalent : forget_versions_equivalent_statement.
Proof.
  intros e vars conts statics hp rd. apply refines_antisymmetric.
  - apply expr_says_any_sound.
    apply says_forget; apply reflexive_map_nil.
  - apply expr_says_any_sound.
    apply forget_says; apply reflexive_map_nil.
Qed.
