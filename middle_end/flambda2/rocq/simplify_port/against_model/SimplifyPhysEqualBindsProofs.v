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


(* The proof of the statement of SimplifyPhysEqualBindsSpec.v. Nothing
   here needs review but that the theorem has the statement of its
   name. Nothing is assumed in this file: the readings, the nine groups
   of contracts and the premises of the statement are premises of the
   theorem, as the statement has them. This file follows no file of the
   compiler: it steps through the Rocq text of Simplify by the names of
   that text, and writes out no function of it.

   The way is that of SimplifyPhysEqualProofs.v, step for step. Two
   things change. Where the text gives the variable a type, the theorem
   of SimplifyBindingProofs.v gives the start of the run
   ([add_variable_starts]). And what is right in the model is said of
   runs: by the fact on physical equality of
   FlambdaModelPrimitiveRunsProofs.v where the prover proves a boolean,
   and by the model's fact that every value of physical equality is a
   boolean. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Name Or_invalid Simple Simplified_named Simplify_primitive_result
  Target_ocaml_int Target_system Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSubkindSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaTypeCreatorsProofs
  FlambdaTypingEnv FlambdaTypingEnvInvariantSpec FlambdaMeetSpec.
From OxCamlFlambda2Types Require FlambdaProversSpec FlambdaProvers
  FlambdaSimplifyPrimitivesProofs FlambdaSimplifyPassSpec
  FlambdaSimplifyPassProofs.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermSpec
  FlambdaPortIntArithInvalidTermProofs FlambdaModelPrimitiveRunsProofs
  FlambdaModelResultTypesFitProofs FlambdaModelTagsSpec SimplifyTactics
  SimplifyIntCompTaggedBindsProofs SimplifyBindingProofs
  SimplifyPhysEqualBindsSpec.
Import ListNotations.

Local Open Scope Z_scope.

Section Under_the_contracts.

  Context (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option name)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)).
  Context (HM : makers R) (HA : accumulator R) (HE : physical_equality R)
    (HU : unary_makers R) (HT : texts X) (HB : binding_texts X)
    (HD : definitions R name_of var_of kind_of)
    (HV : environments R name_of subkind_of) (HF : result_flags).
  Context (good good' : Typing_env.t -> static_env -> env -> Prop)
    (op : P.equality_comparison) (dacc : DA.t) (term : Named.t)
    (dbg : Debuginfo.t) (arg1 : Simple.t) (arg1_ty : T.t)
    (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
    (tenv : Typing_env.t) (arg1_m : simple) (ty1_m : flambda_type)
    (arg2_m : simple) (ty2_m : flambda_type) (x_m : variable).
  Context
    (Hin :
       phys_equal_inputs_read R dacc term op arg1 arg1_ty arg2 arg2_ty
         tenv arg1_m ty1_m arg2_m ty2_m).
  Context
    (Hx : bound_variable_reads var_of x x_m)
    (Hwf : typing_env_well_formed tenv = true)
    (Hfresh : Typing_env.mem None tenv (Name_var x_m) = false)
    (Hfitting : typing_env_fits tenv).
  Context
    (Hty1 : argument_typed tenv arg1_m ty1_m)
    (Hty2 : argument_typed tenv arg2_m ty2_m)
    (Hwf1 : FlambdaProversSpec.well_formed_input tenv ty1_m)
    (Hwf2 : FlambdaProversSpec.well_formed_input tenv ty2_m)
    (Hpoison : ~ two_poisons_of_one_kind ty1_m ty2_m).
  Context
    (Hkeeps :
       forall (ty : T.t) (l : list Z),
         type_reads R ty (these_naked_immediates l) ->
         binding_keeps R X dacc x ty).
  Context (Hvalid : good_valid good).
  Context
    (Hgood :
       good_kept_by_binding good good' tenv x_m
         (Naked_number Kind_naked_immediate)
         (phys_equal op arg1_m arg2_m)).

  Local Abbreviation d := (phys_equal op arg1_m arg2_m).
  Local Abbreviation the_kind := (Naked_number Kind_naked_immediate).
  Local Abbreviation binds :=
    (fun r : SPR.t =>
       result_binds good good' R x_m the_kind tenv d r /\ does_not_reify r).

  (* The accumulator reads as the environment. *)
  Lemma accumulator_read : accumulator_reads R dacc tenv.
  Proof. destruct Hin as (Hacc & _). exact Hacc. Qed.

  (* -------------------------------------------------------------- *)
  (* What the runs of physical equality are                         *)
  (* -------------------------------------------------------------- *)

  (* Every value of physical equality is a boolean. *)
  Lemma bool_runs : runs_typed tenv d any_naked_bool.
  Proof.
    intros statics hp hp' rd rd' vars v _ Hexec.
    apply (proj2 (any_bool_satisfied statics vars v)).
    destruct
      (FlambdaSimplifyPrimitivesProofs.phys_equal_exec statics hp hp' rd
         rd' vars (equality_of_compiler op) arg1_m arg2_m v Hexec)
      as (v1 & v2 & _ & _ & _ & _ & [Hprim | (same & _ & ->)]).
    - exact
        (FlambdaSimplifyPassProofs.phys_equal_yields_bool statics
           (equality_of_compiler op) [v1; v2] v Hprim).
    - destruct op, same; auto.
  Qed.

  (* Where the model's prover proves [b], physical equality runs as the
     constant of the answer for [op]. *)
  Lemma proved_runs (b : bool) :
    FlambdaProvers.Provers.prove_physical_equality tenv ty1_m ty2_m
    = Some (FlambdaProvers.Proof_of_property.Proved b) ->
    runs_as tenv d
      (FlambdaModel.Simple
         (FlambdaSimplifyPassSpec.naked_bool_const
            match op with P.Eq_ => b | P.Neq_ => negb b end)).
  Proof.
    intros Hprove.
    pose proof
      (phys_equal_runs tenv (equality_of_compiler op) arg1_m arg2_m ty1_m
         ty2_m b Hty1 Hty2 Hwf1 Hwf2 Hprove) as H.
    destruct op; exact H.
  Qed.

  (* A term that runs as a constant has, at every value, the type of
     that constant. *)
  Lemma constant_typed (c : const) :
    runs_as tenv d (FlambdaModel.Simple (FlambdaModel.Const c)) ->
    runs_typed tenv d (this_const c).
  Proof.
    intros Hruns statics hp hp' rd rd' vars v Hsat Hrun.
    apply (proj2 (this_const_satisfied statics vars v c)).
    pose proof
      (proj1
         (proj1 (runs_as_simple tenv d (FlambdaModel.Const c)) Hruns statics
            hp hp' rd rd' vars v Hsat Hrun))
      as Hvalue.
    cbn in Hvalue. injection Hvalue as <-. reflexivity.
  Qed.

  (* -------------------------------------------------------------- *)
  (* The variable of the result gets a type                         *)
  (* -------------------------------------------------------------- *)

  (* With a type that reads as the type of the naked immediates of a
     list, and that every value of physical equality has. *)
  Lemma variable_starts (ty : T.t) (l : list Z) :
    type_reads R ty (these_naked_immediates l) ->
    runs_typed tenv d (these_naked_immediates l) ->
    if_returns (DA.add_variable dacc x ty)
      (fun dacc' =>
         exists tenv' : Typing_env.t,
           accumulator_reads R dacc' tenv'
           /\ let_starts good good' tenv x_m the_kind d tenv').
  Proof.
    intros Hty Hruns.
    rewrite <- (these_naked_kind l).
    apply
      (add_variable_starts R X name_of var_of kind_of subkind_of HT HB HD
         HV good good' dacc x ty tenv x_m (these_naked_immediates l) d
         accumulator_read Hx Hty Hwf Hfresh Hfitting).
    - exact (proj1 (proj2 (result_types_fit tenv l))).
    - intros y Hy. rewrite these_naked_no_variable in Hy. destruct Hy.
    - exact Hruns.
    - exact (Hkeeps ty l Hty).
    - exact Hvalid.
    - intros statics hp hp' rd rd' vars valuation v _ _ _ n w Hn.
      rewrite these_naked_no_tag in Hn. destruct Hn.
    - rewrite (these_naked_kind l). exact Hgood.
  Qed.

  (* -------------------------------------------------------------- *)
  (* The whole function                                             *)
  (* -------------------------------------------------------------- *)

  Lemma simplify_binds :
    if_returns
      (SimplifyPort.Simplify_binary_primitive.simplify_phys_equal op dacc
         term dbg arg1 arg1_ty arg2 arg2_ty x)
      binds.
  Proof.
    pose proof Hin
      as (Hacc & _ & Ht1 & _ & Ht2 & a1 & a2 & dbg0 & Hterm & Ha1 & Ha2).
    unfold SimplifyPort.Simplify_binary_primitive.simplify_phys_equal.
    m_with (typing_env_of_accumulator R HA dacc tenv Hacc) as te Hte.
    m_assoc. m_any denv. m_any machine_width.
    m_with
      (prover_phys_equal R HE te arg1_ty arg2_ty tenv ty1_m ty2_m Hte Ht1
         Ht2 Hwf1 Hwf2 Hpoison)
      as answer Hanswer.
    destruct answer as [b | ].
    - (* Proved: the term becomes the constant of the answer. *)
      cbv zeta.
      set (result := match op with P.Eq_ => b | P.Neq_ => negb b end).
      pose proof (proved_runs b (Hanswer b eq_refl)) as Hruns.
      fold result in Hruns.
      m_assoc.
      m_with (type_this_bool R HU machine_width result) as i Hi.
      m_assoc.
      m_with Hi as ty Hty.
      m_with
        (variable_starts ty [if result then 1 else 0] Hty
           (constant_typed _ Hruns))
        as dacc' (tenv' & Hacc' & Hstarts).
      m_with (make_bool_constant R HE machine_width result) as s Hs.
      m_with (make_simple R HM s) as named ->.
      m_weaken
        (if_returns_both _ _ _
           (make_result R HM (SimplifyPort.decl.Flambda.Simple s) false
              dacc')
           (flag_of_create HF (SimplifyPort.decl.Flambda.Simple s) false
              dacc'))
        as r [Hr Hflag].
      destruct r as [simplified | f]; [ | contradiction].
      destruct Hr as [Hdacc Hnamed].
      destruct (SPR.simplified_named simplified) as [sn | ] eqn:Hsn;
        [ | contradiction].
      cbn [is_the_term] in Hnamed.
      split.
      + unfold result_binds. rewrite Hsn. cbv beta iota.
        exists
          (FlambdaModel.Simple
             (FlambdaSimplifyPassSpec.naked_bool_const result)),
          tenv'.
        rewrite Hnamed, Hdacc.
        split;
          [ | split; [exact Hruns | split; [exact Hacc' | exact Hstarts]]].
        eexists. split; [exact Hs | reflexivity].
      + unfold does_not_reify. rewrite Hsn. exact Hflag.
    - (* Unknown: the term stays, with the type of the two booleans. *)
      m_assoc.
      m_with (type_any_naked_bool R HE machine_width) as bools Hbools.
      m_assoc.
      m_with Hbools as ty Hty.
      m_with (variable_starts ty all_bools Hty bool_runs)
        as dacc' (tenv' & Hacc' & Hstarts).
      m_weaken
        (if_returns_both _ _ _ (make_result R HM term false dacc')
           (flag_of_create HF term false dacc'))
        as r [Hr Hflag].
      destruct r as [simplified | f]; [ | contradiction].
      destruct Hr as [Hdacc Hnamed].
      destruct (SPR.simplified_named simplified) as [sn | ] eqn:Hsn;
        [ | contradiction].
      rewrite Hterm in Hnamed. cbn [is_the_term] in Hnamed.
      split.
      + unfold result_binds. rewrite Hsn. cbv beta iota.
        exists d, tenv'. rewrite Hnamed, Hdacc.
        split; [ | split; [ | split; [exact Hacc' | exact Hstarts]]].
        * cbn [result_term_reads]. right. left.
          exists (P.Phys_equal op), a1, a2,
            (FlambdaPrimitiveModel.Phys_equal (equality_of_compiler op)),
            arg1_m, arg2_m.
          split; [reflexivity | ].
          split; [reflexivity | ].
          split; [exact Ha1 | split; [exact Ha2 | reflexivity]].
        * intros statics hp hp' rd rd' vars v _ Hrun. exact Hrun.
      + unfold does_not_reify. rewrite Hsn. exact Hflag.
  Qed.

End Under_the_contracts.

(* THE THEOREM. The readings, the nine groups and the premises on the
   inputs are its premises. *)
Theorem simplify_phys_equal_binds : simplify_phys_equal_binds_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HM HA HE HU HT HB HD HV HF
    good good' op dacc term dbg arg1 arg1_ty arg2 arg2_ty x tenv arg1_m
    ty1_m arg2_m ty2_m x_m Hin Hty1 Hty2 Hwf1 Hwf2 Hpoison Hbinds.
  destruct Hbinds
    as (Hx & Hfresh & Hwf & Hfitting & Hkeeps & Hvalid & Hgood).
  exact
    (simplify_binds R X name_of var_of kind_of subkind_of HM HA HE HU HT HB
       HD HV HF good good' op dacc term dbg arg1 arg1_ty arg2 arg2_ty x tenv
       arg1_m ty1_m arg2_m ty2_m x_m Hin Hx Hwf Hfresh Hfitting Hty1 Hty2
       Hwf1 Hwf2 Hpoison
       (fun ty l H => Hkeeps ty _ H (ex_intro _ l eq_refl)) Hvalid Hgood).
Qed.
