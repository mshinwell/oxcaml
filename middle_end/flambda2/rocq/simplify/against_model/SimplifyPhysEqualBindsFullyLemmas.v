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


(* THE LEMMAS OF THE PROOF OF [phys_equal_binds_fully]
   (SimplifyBinaryBindsFullyProofs.v), under the contracts. A file of
   lemmas: it has no statement of its own and no theorem. Nothing is
   assumed in it: the readings, the groups of contracts and the
   premises are the context of its section. This file follows no file
   of the compiler: it steps through the Rocq text of Simplify by the
   names of that text, and writes out no function of it.

   THE WAY IS THAT OF SimplifyPhysEqualBindsProofs.v, LINE FOR LINE,
   and the lemmas of that file that are outside its section are used
   as they are. Three things change. Where the text gives the variable
   a type, the lemma of SimplifyBindsFullyProofs.v on the binding
   ([add_variable_binds_fully]) is used in the place of the theorem of
   SimplifyBindingProofs.v. Where a result is made, the lemma
   [created_fully] of that file says it in the form of
   SimplifyBindsFullySpec.v. And an Invalid result is said in the
   weaker form ([invalid_fully]). *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Name Or_invalid Simple Simplified_named Simplify_primitive_result
  Target_ocaml_int Target_system Variable_.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSubkindSpec.
From OxCamlFlambda2 Require FlambdaPrimitive.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaTypeCreatorsProofs
  FlambdaTypingEnv FlambdaTypingEnvInvariantSpec FlambdaMeetSpec.
From OxCamlFlambda2Types Require FlambdaProversSpec FlambdaProvers
  FlambdaSimplifyPrimitivesProofs FlambdaSimplifyPassSpec
  FlambdaSimplifyPassProofs.
From SimplifyAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermSpec
  FlambdaPortIntArithInvalidTermProofs FlambdaModelPrimitiveRunsProofs
  FlambdaModelResultTypesFitProofs FlambdaModelTagsSpec SimplifyTactics
  SimplifyIntCompTaggedBindsProofs SimplifyBindingProofs
  SimplifyPhysEqualBindsSpec SimplifyNamedBindsAsProofs
  SimplifyBindsFullySpec SimplifyBindsFullyProofs.
Import ListNotations.

Local Open Scope Z_scope.

Section Under_the_contracts.

  Context (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option name)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)).
  Context (HM : makers R) (HA : accumulator R) (HE : physical_equality R)
    (HU : unary_makers R) (HT : texts X) (HB : binding_texts X)
    (HD : definitions R name_of var_of kind_of)
    (HV : environments R name_of subkind_of) (HF : result_flags).
  Context (U : up_readings) (HNm : result_names R U)
    (kept : DA.t -> DA.t -> Prop) (Hkadd : kept_by_add_variable kept).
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
       result_binds_fully (result_term_reads R) U kept good good' R x_m
         the_kind tenv d dacc r
       /\ does_not_reify r).

  (* The environment is a reading of the accumulator. *)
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
      (FlambdaTermLanguage.Simple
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
    runs_as tenv d (FlambdaTermLanguage.Simple (FlambdaIdentifiers.Const c)) ->
    runs_typed tenv d (this_const c).
  Proof.
    intros Hruns statics hp hp' rd rd' vars v Hsat Hrun.
    apply (proj2 (this_const_satisfied statics vars v c)).
    pose proof
      (proj1
         (proj1 (runs_as_simple tenv d (FlambdaIdentifiers.Const c)) Hruns statics
            hp hp' rd rd' vars v Hsat Hrun))
      as Hvalue.
    cbn in Hvalue. injection Hvalue as <-. reflexivity.
  Qed.

  (* -------------------------------------------------------------- *)
  (* The variable of the result gets a type                         *)
  (* -------------------------------------------------------------- *)

  (* With a type whose reading is the type of the naked immediates of a
     list, a type that every value of physical equality has. *)
  Lemma variable_starts (ty : T.t) (l : list Z) :
    type_reads R ty (these_naked_immediates l) ->
    runs_typed tenv d (these_naked_immediates l) ->
    if_returns (DA.add_variable dacc x ty)
      (fun dacc' =>
         exists tenv' : Typing_env.t,
           accumulator_reads R dacc' tenv'
           /\ after_binding kept good good' tenv x_m the_kind d dacc tenv'
                dacc').
  Proof.
    intros Hty Hruns.
    rewrite <- (these_naked_kind l).
    apply
      (add_variable_binds_fully R X name_of var_of kind_of subkind_of HT HB
         HD HV kept Hkadd good good'
         dacc x ty tenv x_m (these_naked_immediates l) d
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
      (Simplify.Simplify_binary_primitive.simplify_phys_equal op dacc
         term dbg arg1 arg1_ty arg2 arg2_ty x)
      binds.
  Proof.
    pose proof Hin
      as (Hacc & _ & Ht1 & _ & Ht2 & a1 & a2 & dbg0 & Hterm & Ha1 & Ha2).
    unfold Simplify.Simplify_binary_primitive.simplify_phys_equal.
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
      apply
        (created_fully R U HM HF HNm kept good good' x_m the_kind tenv d dacc
           (Simplify.decl.Flambda.Simple s)
           (FlambdaTermLanguage.Simple
              (FlambdaSimplifyPassSpec.naked_bool_const result))
           dacc').
      + intros sn Hsn. cbn [is_the_term] in Hsn. rewrite Hsn.
        eexists. split; [exact Hs | reflexivity].
      + exact (runs_as_named_as good tenv the_kind d _ Hruns).
      + exact
          (after_binding_gives kept R good good' tenv x_m the_kind d dacc
             tenv' dacc' Hacc' Hstarts).
    - (* Unknown: the term stays, with the type of the two booleans. *)
      m_assoc.
      m_with (type_any_naked_bool R HE machine_width) as bools Hbools.
      m_assoc.
      m_with Hbools as ty Hty.
      m_with (variable_starts ty all_bools Hty bool_runs)
        as dacc' (tenv' & Hacc' & Hstarts).
      apply
        (created_fully R U HM HF HNm kept good good' x_m the_kind tenv d dacc
           term d dacc').
      + intros sn Hsn. rewrite Hterm in Hsn. cbn [is_the_term] in Hsn.
        rewrite Hsn. cbn [binary_result_reads]. right.
        exists (P.Phys_equal op), a1, a2,
          (FlambdaPrimitive.Phys_equal (equality_of_compiler op)),
          arg1_m, arg2_m.
        split; [reflexivity | ].
        split; [reflexivity | ].
        split; [exact Ha1 | split; [exact Ha2 | reflexivity]].
      + apply (runs_as_named_as good tenv the_kind d d).
        intros statics hp hp' rd rd' vars v _ Hrun. exact Hrun.
      + exact
          (after_binding_gives kept R good good' tenv x_m the_kind d dacc
             tenv' dacc' Hacc' Hstarts).
  Qed.

End Under_the_contracts.
