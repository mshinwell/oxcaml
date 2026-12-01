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

(* The proof of SimplifyPhysEqualStatesSpec.v. Each of the twelve
   declared calls of the walk is in the list of record, so it keeps the
   states of record ([k_...], by [keeps_by]); the walk is by the tactics
   of SimplifyStatesProofs.v, each call a step [walk] with what it keeps
   and, where the proof uses it, its claim; a reading made at a state is
   carried to the end by [carry]. The model's side is the landed lemmas
   of SimplifyPhysEqualProofs.v.

   This file follows no file of the compiler. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require Import FlambdaModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProversSpec FlambdaSimplifyPassSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_primitive Simple
  Simplified_named Or_invalid Simplify_primitive_result Target_ocaml_int
  Target_system.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  SimplifyOutcomeSpec SimplifyReadingsSpec SimplifyContractsSpec
  SimplifyAccumulatorContractsSpec SimplifyPhysEqualContractsSpec
  SimplifyPhysEqualSpec SimplifyPhysEqualProofs SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifyStateLawsSpec
  SimplifyPhysEqualStatesSpec.
Import ListNotations.

Section Keeps.
  Variable starts : run_start -> Prop.
  Abbreviation St := (record_states starts).

  Lemma k_typing_env (dacc : DA.t) : call_keeps St dacc (DA.typing_env dacc).
  Proof.
    keeps_by (mk_call _ _ (fun p => DA.typing_env p)) dacc
      using (in_list calls_Downwards_acc).
  Qed.

  Lemma k_denv (dacc : DA.t) : call_keeps St dacc (DA.denv dacc).
  Proof.
    keeps_by (mk_call _ _ (fun p => DA.denv p)) dacc
      using (in_list calls_Downwards_acc).
  Qed.

  Lemma k_machine_width (denv : DE.t) :
    call_keeps St denv (DE.machine_width denv).
  Proof.
    keeps_by (mk_call _ _ (fun p => DE.machine_width p)) denv
      using (in_list calls_Downwards_env).
  Qed.

  Lemma k_prover (te : T.Typing_env.t) (ty1 ty2 : T.t) :
    call_keeps St (te, ty1, ty2) (T.prove_physical_equality te ty1 ty2).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p => T.prove_physical_equality (F (F p)) (S (F p)) (S p)))
      (te, ty1, ty2) using (in_list calls_Flambda2_types).
  Qed.

  Lemma k_bool (mw : SimplifyPort.decl.Target_system.Machine_width.t)
      (b : bool) :
    call_keeps St (mw, b) (SimplifyPort.decl.Target_ocaml_int.bool_ mw b).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p => SimplifyPort.decl.Target_ocaml_int.bool_ (F p) (S p)))
      (mw, b) using (in_list calls_Target_ocaml_int).
  Qed.

  Lemma k_this_naked_immediate (i : SimplifyPort.decl.Target_ocaml_int.t) :
    call_keeps St i (T.this_naked_immediate i).
  Proof.
    keeps_by (mk_call _ _ (fun p => T.this_naked_immediate p)) i
      using (in_list calls_Flambda2_types).
  Qed.

  Lemma k_add_variable (dacc : DA.t) (x : Bound_var.t) (ty : T.t) :
    call_keeps St (dacc, x, ty) (DA.add_variable dacc x ty).
  Proof.
    keeps_by (mk_call _ _ (fun p => DA.add_variable (F (F p)) (S (F p)) (S p)))
      (dacc, x, ty) using (in_list calls_Downwards_acc).
  Qed.

  Lemma k_untagged_const_bool
      (mw : SimplifyPort.decl.Target_system.Machine_width.t) (b : bool) :
    call_keeps St (mw, b) (Simple.untagged_const_bool mw b).
  Proof.
    keeps_by (mk_call _ _ (fun p => Simple.untagged_const_bool (F p) (S p)))
      (mw, b) using (in_list calls_Simple).
  Qed.

  Lemma k_create_simple (c : Simple.t) :
    call_keeps St c (Named.create_simple c).
  Proof.
    keeps_by (mk_call _ _ (fun p => Named.create_simple p)) c
      using (in_list calls_Flambda).
  Qed.

  Lemma k_create_result (term : Named.t) (b : bool) (dacc : DA.t) :
    call_keeps St (term, b, dacc) (SPR.create term b dacc).
  Proof.
    keeps_by (mk_call _ _ (fun p => SPR.create (F (F p)) (S (F p)) (S p)))
      (term, b, dacc) using (in_list calls_Simplify_primitive_result).
  Qed.

  Lemma k_all_bools (mw : SimplifyPort.decl.Target_system.Machine_width.t) :
    call_keeps St mw (SimplifyPort.decl.Target_ocaml_int.all_bools mw).
  Proof.
    keeps_by
      (mk_call _ _ (fun p => SimplifyPort.decl.Target_ocaml_int.all_bools p))
      mw using (in_list calls_Target_ocaml_int).
  Qed.

  Lemma k_these_naked_immediates
      (bools : SimplifyPort.decl.Target_ocaml_int.Set_.t) :
    call_keeps St bools (T.these_naked_immediates bools).
  Proof.
    keeps_by (mk_call _ _ (fun p => T.these_naked_immediates p)) bools
      using (in_list calls_Flambda2_types).
  Qed.
End Keeps.

Theorem phys_equal_correct_states : phys_equal_correct_states_statement.
Proof.
  intros starts Rs tc cr N tn nr Laws G op dacc term dbg arg1 arg1_ty arg2
    arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m Hty1 Hty2 Hwf1 Hwf2 Hpoison Hnb
    n s0 Hok0 [Hin Hfresh] Hx.
  pose proof (reached_stays_laws list_of_record (simplify_start starts)
                (simplify_seed starts)) as L.
  destruct Laws as [F _ AF _ _ _ _ _ _ _].
  destruct G as [Gte Gpr Gmb Gab Gms Gmr Gmv].
  destruct Hin as (Hacc & _ & Ht1 & _ & Ht2 & b1 & b2 & dbg0 & Hterm & _ & _).
  held_split L.
  unfold SimplifyPort.Simplify_binary_primitive.simplify_phys_equal.
  walk L (k_typing_env starts dacc)
    with (Gte dacc tenv) as te s1 Hte.
  specialize (Hte Hacc).
  walk L (k_denv starts dacc) as denv s2.
  walk L (k_machine_width starts denv) as mw s3.
  walk L (k_prover starts te arg1_ty arg2_ty)
    with (Gpr te arg1_ty arg2_ty tenv ty1_m ty2_m)
    as answer s4 Hans.
  specialize (Hans ltac:(carry F L Hte) ltac:(carry F L Ht1)
                ltac:(carry F L Ht2) Hwf1 Hwf2 Hpoison).
  destruct answer as [b | ].
  - (* Proved: the term becomes the constant of the answer. *)
    cbv zeta.
    set (result := match op with P.Eq_ => b | P.Neq_ => negb b end).
    walk L (k_bool starts mw result) as i s5.
    walk L (k_this_naked_immediate starts i) as ty s6.
    walk L (k_add_variable starts dacc x ty) as dacc' s7.
    walk L (k_untagged_const_bool starts mw result)
      with (Gmb mw result) as c s8 Hc.
    walk L (k_create_simple starts c)
      with (Gms c) as named s9 Hnamed.
    subst named.
    walk_end L (k_create_result starts _ _ _)
      with (Gmr _ _ _) as r s10 Hr.
    destruct r as [simplified | f]; [ | contradiction].
    destruct Hr as [_ Hnamed].
    destruct (SPR.simplified_named simplified) as [sn | ] eqn:Hsn;
      [ | contradiction].
    cbn [is_the_term] in Hnamed.
    eexists. split.
    + unfold result_reads. rewrite Hsn. cbv beta iota. rewrite Hnamed.
      eexists. split; [carry F L Hc | reflexivity].
    + exact (phys_equal_simple_correct tenv op arg1_m arg2_m ty1_m ty2_m b
               Hty1 Hty2 Hwf1 Hwf2 (Hans b eq_refl)).
  - (* Unknown: the term stays, with the type of the two booleans. *)
    walk L (k_all_bools starts mw)
      with (Gab mw) as bools s5 Hb.
    walk L (k_these_naked_immediates starts bools)
      with Hb as ty s6 Htyr.
    walk L (k_add_variable starts dacc x ty)
      with (Gmv dacc x ty tenv
              FlambdaTypeGrammar.any_naked_bool) as dacc' s7 Hv.
    destruct (Hv (proj2 (AF s0 s6 dacc tenv
                    ltac:(stays_chain L) ltac:(held_solve L)) Hacc)
                Hnb ltac:(carry F L Hfresh) Htyr any_naked_bool_no_alias
                any_naked_bool_not_singleton)
      as (ty' & Hvar & Hty').
    walk_end L (k_create_result starts _ _ _)
      with (Gmr _ _ _) as r s8 Hr.
    assert (Hty'7 : held (record_states starts) s7 ty')
      by exact (variable_type_held _ _ F s7 dacc' x ty' ltac:(assumption)
                  ltac:(held_solve L) Hvar).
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
    split; [carry F L Hvar | split; [carry F L Hty' | left]].
    split; [exact Hterm | reflexivity].
Qed.
