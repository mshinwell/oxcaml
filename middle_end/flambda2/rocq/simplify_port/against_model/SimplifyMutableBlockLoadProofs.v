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


(* The proofs of the two statements of SimplifyMutableBlockLoadSpec.v.
   Nothing here needs review but that each theorem has the statement
   of its name. Nothing is assumed in this file: the readings, the
   six groups of contracts and the premises of the statement are
   premises of the theorem, as the statement has them. This file
   follows no file of the compiler: it steps through the Rocq text of
   Simplify by the names of that text, and writes out no function of
   it.

   The way. Where the argument is a constant, the model's fact that a
   load from a constant has no value
   (FlambdaModelBlockLoadRunsProofs.v). Where it is not, the declared
   [SPR.create_unknown] runs as its text (the claim of text), and the
   proof steps through that text: the type reads as the unknown type
   of the kind of the values; the theorem of SimplifyBindingProofs.v
   gives the start of the run ([add_variable_starts]), with the
   model's facts that every value of a load has that type and that
   the type fits every environment; and the text of [create] makes
   the result, with the term that the declared
   [Simplified_named.create] returns and the flag false. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
Require SimplifyPort.Simplify_primitive_result.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Mutability Name Or_invalid Simple Simplified_named
  Simplify_primitive_result Target_ocaml_int Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSubkindSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermSpec
  FlambdaPortIntArithInvalidTermProofs FlambdaModelTagsSpec
  FlambdaModelBlockLoadRunsProofs SimplifyTactics SimplifyBindingProofs
  SimplifyMutableBlockLoadSpec.
Import ListNotations.

Local Open Scope Z_scope.

Section Under_the_contracts.

  Context (R : readings) (X : expr_readings) (B : block_readings)
    (name_of : SimplifyPort.decl.Name.t -> option name)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)).
  Context (HM : makers R) (HT : texts X) (HB : binding_texts X)
    (HD : definitions R name_of var_of kind_of)
    (HV : environments R name_of subkind_of) (HK : block_access R).
  Context (good good' : Typing_env.t -> static_env -> env -> Prop)
    (access_kind : P.Block_access_kind.t)
    (field : SimplifyPort.decl.Target_ocaml_int.t) (original_prim : P.t)
    (dacc : DA.t) (term : Named.t) (dbg : Debuginfo.t) (arg : Simple.t)
    (arg_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t)
    (kind_m : FlambdaPrimitiveModel.block_access_kind)
    (mut : SimplifyPort.decl.Mutability.t) (field_m : Z) (arg_m : simple)
    (x_m : variable).

  Local Abbreviation d :=
    (block_load kind_m (mutability_of_compiler mut) field_m arg_m).
  Local Abbreviation binds :=
    (fun r : SPR.t =>
       result_binds_as (block_result_term_reads R B) good good' R x_m Value
         tenv d r
       /\ does_not_reify r).

  Context
    (Hin :
       block_load_inputs_read R B dacc term original_prim arg tenv kind_m
         mut field_m arg_m).
  Context
    (Hx : bound_variable_reads var_of x x_m)
    (Hwf : typing_env_well_formed tenv = true)
    (Hfresh : Typing_env.mem None tenv (Name_var x_m) = false)
    (Hfitting : typing_env_fits tenv).
  Context
    (Hkeeps :
       forall ty : T.t,
         type_reads R ty (unknown Value) -> binding_keeps R X dacc x ty).
  Context (Hvalid : good_valid good).
  Context (Hgood : good_kept_by_binding good good' tenv x_m Value d).

  (* -------------------------------------------------------------- *)
  (* The variable of the result gets the unknown type               *)
  (* -------------------------------------------------------------- *)

  Lemma variable_starts (ty : T.t) :
    type_reads R ty (unknown Value) ->
    if_returns (DA.add_variable dacc x ty)
      (fun dacc' =>
         exists tenv' : Typing_env.t,
           accumulator_reads R dacc' tenv'
           /\ let_starts good good' tenv x_m Value d tenv').
  Proof.
    intros Hty. destruct Hin as (Hacc & _).
    apply
      (add_variable_starts R X name_of var_of kind_of subkind_of HT HB HD
         HV good good' dacc x ty tenv x_m (unknown Value) d Hacc Hx Hty Hwf
         Hfresh Hfitting).
    - exact (unknown_fits tenv Value).
    - intros y Hy. destruct Hy.
    - exact
        (block_load_runs_typed tenv kind_m (mutability_of_compiler mut)
           field_m arg_m).
    - exact (Hkeeps ty Hty).
    - exact Hvalid.
    - intros statics hp hp' rd rd' vars valuation v _ _ _ n w Hn.
      destruct Hn.
    - exact Hgood.
  Qed.

  (* -------------------------------------------------------------- *)
  (* The result that the text makes                                 *)
  (* -------------------------------------------------------------- *)

  (* Of a result as the text has it: it is Ok, its term is the term
     given, its flag is false, and its accumulator reads as an
     environment that follows the [Let]. *)
  Let kept (rt : SimplifyPort.Simplify_primitive_result.t) : Prop :=
    match rt with
    | SimplifyPort.decl.Simplified_named.Simplified s =>
      match SimplifyPort.Simplify_primitive_result.simplified_named s with
      | SimplifyPort.decl.Or_invalid.Ok sn =>
        is_the_term term (SimplifyPort.decl.Simplified_named.named sn)
        /\ SimplifyPort.Simplify_primitive_result.try_reify s = false
        /\ exists tenv' : Typing_env.t,
             accumulator_reads R
               (SimplifyPort.Simplify_primitive_result.dacc s) tenv'
             /\ let_starts good good' tenv x_m Value d tenv'
      | SimplifyPort.decl.Or_invalid.Invalid => False
      end
    | SimplifyPort.decl.Simplified_named.Rewritten _ => False
    end.

  (* The text of [create], on an accumulator that reads so. *)
  Lemma create_kept (dacc' : DA.t) (tenv' : Typing_env.t) :
    accumulator_reads R dacc' tenv' ->
    let_starts good good' tenv x_m Value d tenv' ->
    if_returns (SimplifyPort.Simplify_primitive_result.create term false dacc')
      kept.
  Proof.
    intros Hacc' Hstarts.
    unfold SimplifyPort.Simplify_primitive_result.create.
    m_assoc. m_any denv. m_any machine_width.
    m_with (named_of_term R HK machine_width term) as sn Hsn.
    m_ret. cbn.
    split; [exact Hsn | split; [reflexivity | ]].
    exists tenv'. split; [exact Hacc' | exact Hstarts].
  Qed.

  (* Such a result of the text is the reading of a result that gives
     the [Let] what its rules take. *)
  Lemma kept_binds (r : SPR.t) : kept (result_text r) -> binds r.
  Proof.
    pose proof Hin
      as (_ & _ & kind & field0 & a & dbg0 & Hprim & Hterm & Hkind & Hfield
          & Ha).
    destruct r as [simplified | f]; cbn; [ | intros []].
    destruct (SPR.simplified_named simplified) as [sn | ] eqn:Hsn;
      [ | intros []].
    intros (Hnamed & Hflag & tenv' & Hacc' & Hstarts).
    rewrite Hterm, Hprim in Hnamed. cbn [is_the_term] in Hnamed.
    split.
    - unfold result_binds_as. rewrite ?Hsn. cbv beta iota.
      exists d, tenv'. rewrite Hnamed.
      split; [ | split; [ | split; [exact Hacc' | exact Hstarts]]].
      + cbn [block_result_term_reads]. left.
        exists kind_m, arg_m.
        split; [exact Hkind | split; [exact Ha | ]].
        rewrite Hfield. reflexivity.
      + intros statics hp hp' rd rd' vars v _ Hrun. exact Hrun.
    - unfold does_not_reify. rewrite ?Hsn. exact Hflag.
  Qed.

  (* -------------------------------------------------------------- *)
  (* The whole function                                             *)
  (* -------------------------------------------------------------- *)

  Lemma simplify_binds :
    if_returns
      (SimplifyPort.Simplify_unary_primitive.simplify_mutable_block_load
         access_kind field original_prim dacc term dbg arg arg_ty x)
      binds.
  Proof.
    pose proof Hin
      as (Hacc & Harg & kind & field0 & a & dbg0 & Hprim & Hterm & Hkind
          & Hfield & Ha).
    unfold
      SimplifyPort.Simplify_unary_primitive.simplify_mutable_block_load.
    m_with (constant_is_constant R HK arg arg_m Harg) as constant Hconstant.
    destruct constant.
    - (* A constant: Invalid, and the load has no value. *)
      destruct (Hconstant eq_refl) as (c & ->).
      m_weaken (make_invalid R HM dacc) as r Hr.
      destruct r as [simplified | f]; [ | contradiction].
      cbn [is_invalid_result] in Hr.
      split.
      + unfold result_binds_as. rewrite Hr.
        exact
          (load_of_constant_never_runs tenv kind_m
             (mutability_of_compiler mut) field_m c).
      + unfold does_not_reify. rewrite Hr. exact I.
    - (* No constant: the term stays, with the unknown type. *)
      destruct kind as [tag size field_kind | size | tag size fk shape];
        [ | discriminate Hkind | discriminate Hkind].
      rewrite Hprim.
      m_with (result_kind_of_load R HK tag size field_kind mut field0 a)
        as k Hk.
      cbv beta in Hk. subst k.
      apply
        (via_text _ result_text _ binds kept
           (text_create_unknown R HK dacc x K.Value term));
        [ | exact kept_binds].
      unfold SimplifyPort.Simplify_primitive_result.create_unknown.
      m_with (type_unknown R HK K.Value) as ty Hty.
      m_with (variable_starts ty Hty) as dacc' (tenv' & Hacc' & Hstarts).
      exact (create_kept dacc' tenv' Hacc' Hstarts).
  Qed.

End Under_the_contracts.

(* THE THEOREM. The readings, the six groups and the premises on the
   inputs are its premises. *)
Theorem simplify_mutable_load_binds : simplify_mutable_load_binds_statement.
Proof.
  intros R X B name_of var_of kind_of subkind_of HM HT HB HD HV HK good
    good' access_kind field original_prim dacc term dbg arg arg_ty x tenv
    kind_m mut field_m arg_m x_m d Hin Hbinds.
  destruct Hbinds
    as (Hx & Hfresh & Hwf & Hfitting & Hkeeps & Hvalid & Hgood).
  exact
    (simplify_binds R X B name_of var_of kind_of subkind_of HM HT HB HD HV
       HK good good' access_kind field original_prim dacc term dbg arg
       arg_ty x tenv kind_m mut field_m arg_m x_m Hin Hx Hwf Hfresh
       Hfitting (fun ty H => Hkeeps ty _ H eq_refl) Hvalid Hgood).
Qed.

Theorem result_binds_as_itself : result_binds_as_itself_statement.
Proof.
  intros good good' R x_m kind tenv d r. unfold result_binds.
  unfold result_binds_as. reflexivity.
Qed.
