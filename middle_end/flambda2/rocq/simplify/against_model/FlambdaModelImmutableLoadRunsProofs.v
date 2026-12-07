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

(* The proofs of the statements of FlambdaModelImmutableLoadRunsSpec.v.
   Nothing here needs review but that each theorem has the statement
   of its name. Nothing is assumed in this file. It names the model
   and the files of this folder about the model's runs, and no file
   of the compiler.

   The shape names nothing: its fields are unknown types and one
   alias type, and neither has a naked immediate that is the result
   of a relation. Where the prover answers a simple, the model's
   contract of the prover gives the field, and the model's
   [meet_answer_no_location] that no value of the type is a
   location, so the load is the model's load of a value. Where the
   load has run on a block of values, the model's
   [immutable_block_with_size_at_least_satisfied] gives the type of
   the shape.

   WHAT FOLLOWS A PROOF OF THE MODEL. Where the proof of [load_known]
   shows what the load gives, it follows the model's proof of
   [let_block_load] (deprecated/simplify/FlambdaSimplifyProjectionsProofs.v),
   step for step, with [unary_prim_exec] in the place of
   [unary_prim_value]. The proof of [load_of_a_block] begins with the
   case analyses of the model's proof of [block_load_defined]
   (types/provers/FlambdaProversProofs.v), adapted. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaPrimitive FlambdaPrimitiveSpec
  FlambdaPrimitiveLawsProofs FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaTypeCreatorsSpec
  FlambdaTypeCreatorsProofs FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaProvers FlambdaProversSpec
  FlambdaProversProofs FlambdaSimplifyPrimitivesSpec
  FlambdaSimplifyPrimitivesProofs FlambdaSimplifyProjectionsSpec
  FlambdaSimplifyProjectionsProofs.
From SimplifyAgainstModel Require Import FlambdaModelPrimitiveRunsSpec
  FlambdaModelPrimitiveRunsProofs FlambdaModelBlockLoadRunsSpec
  FlambdaModelBlockLoadRunsProofs FlambdaModelTagsSpec
  FlambdaModelImmutableLoadRunsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* 0. The shape of a load                                                   *)
(* ======================================================================== *)

(* The unknown types of the first fields of a block of values name
   nothing in a relation. *)
Lemma unknown_types_no_names
    (of_relations : list (Relation.t * name) -> list name) (n : nat)
    (l : list flambda_type) :
  unknown_types_from_shape (Scannable Value_only) n = Some l ->
  flat_map (names_in of_relations) l = [].
Proof.
  revert l. induction n as [ | index IH]; intros l.
  - cbn. intros H. injection H as <-. reflexivity.
  - cbn.
    destruct (unknown_types_from_shape (Scannable Value_only) index)
      as [before | ];
      [ | discriminate].
    intros H. injection H as <-.
    rewrite flat_map_app, (IH before eq_refl). reflexivity.
Qed.

Theorem load_shape_no_names : load_shape_no_names_statement.
Proof.
  intros of_relations kind field x shape.
  unfold load_shape, immutable_block_with_size_at_least.
  destruct (size_at_least_field_tys _ _ _) as [field_tys | ] eqn:Hfields;
    [ | discriminate].
  assert (Hnone : flat_map (names_in of_relations) field_tys = []).
  { revert Hfields. cbn.
    destruct (unknown_types_from_shape (Scannable Value_only) (Z.to_nat field))
      as [before | ] eqn:Hbefore;
      [ | discriminate].
    intros Hfields. injection Hfields as <-.
    rewrite flat_map_app.
    rewrite (unknown_types_no_names of_relations _ before Hbefore).
    reflexivity. }
  destruct (row_like_for_blocks_create _ _ _ _) as [blocks | ] eqn:Hblocks;
    [ | discriminate].
  intros H. injection H as <-.
  assert
    (Hblocks_none : names_of_row_like_for_blocks of_relations blocks = []).
  { revert Hblocks. unfold row_like_for_blocks_create.
    destruct (access_tag kind) as [tag | ]; cbn.
    - destruct (Z.ltb _ _); [ | discriminate].
      intros Hblocks. injection Hblocks as <-. cbn. rewrite Hnone.
      reflexivity.
    - intros Hblocks. injection Hblocks as <-. cbn. rewrite Hnone.
      reflexivity. }
  cbn. rewrite Hblocks_none. reflexivity.
Qed.

(* ======================================================================== *)
(* 1. Where the prover answers a [Simple]                                   *)
(* ======================================================================== *)

Theorem load_known : load_known_statement.
Proof.
  intros tenv kind mut field arg ty s Hty Hanswer.
  assert (Hno : no_location tenv ty).
  { exact (meet_answer_no_location _ tenv ty _ Hanswer ltac:(discriminate)). }
  assert
    (Hrun :
       ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
         (vars : env) (r : value),
         env_satisfies_strictly tenv statics vars ->
         exec_named statics hp rd vars (block_load kind mut field arg)
         = Some (r, hp', rd') ->
         eval_simple vars s = Some r ∧ hp' = hp ∧ rd' = rd).
  { intros statics hp hp' rd rd' vars r Hsat Hexec. unfold block_load in Hexec.
    destruct (unary_prim_exec statics hp hp' rd rd' vars _ arg r Hexec)
      as (v & Hv & -> & -> & [[_ Hprim] | (l & c & -> & _)]).
    - destruct (argument_typed_satisfied tenv statics vars arg ty v Hsat Hty Hv)
        as (valuation & Hsatisfied & Hagrees & Htyped).
      destruct (block_load_defined statics kind mut field v r Hprim)
        as (_ & Hdomain & tag & fields & Hblock & Hnth).
      pose proof
        (meet_block_field_simple_sound Name_mode.normal Value (Z.to_nat field)
           statics valuation tenv ty v Hsatisfied I Htyped Hdomain)
        as Hsound.
      cbv beta in Hsound. rewrite Hanswer in Hsound.
      destruct Hsound as (tag' & fields' & field' & Hblock' & Hnth' & Hs).
      rewrite Hblock in Hblock'. injection Hblock' as <- <-.
      rewrite Hnth in Hnth'. injection Hnth' as <-.
      split; [ | split; reflexivity].
      rewrite
        (simple_in_terms_agrees tenv valuation vars s Hagrees
           (proj1 provers_answer_in_terms Value (Z.to_nat field) tenv ty s
              Hanswer)).
      exact Hs.
    - exfalso.
      destruct
        (argument_typed_satisfied tenv statics vars arg ty _ Hsat Hty Hv)
        as (valuation & Hsatisfied & _ & Htyped).
      exact (Hno statics valuation l Hsatisfied Htyped). }
  split; [ | split].
  - apply (proj2 (runs_as_simple tenv (block_load kind mut field arg) s)).
    exact Hrun.
  - exact
      (proj1 provers_answer_in_terms Value (Z.to_nat field) tenv ty s Hanswer).
  - intros statics hp hp' rd rd' vars v Hsat Hexec.
    apply (proj2 (alias_satisfied statics vars v Value s)). split.
    + exact (proj1 (Hrun statics hp hp' rd rd' vars v Hsat Hexec)).
    + exact
        (type_satisfied_kind statics vars v (unknown Value)
           (block_load_runs_typed tenv kind mut field arg statics hp hp' rd
              rd' vars v Hsat Hexec)).
Qed.

(* ======================================================================== *)
(* 2. Where the load stays                                                  *)
(* ======================================================================== *)

(* A load that has a value on a value: the value is a block, of the
   tag of the access kind where it is known, that has the field, and
   the value of the load is that field. *)
Lemma load_of_a_block (statics : static_env) (kind : block_access_kind)
    (mut : mutability) (field : Z) (v r : value) :
  eval_prim statics (Unary (Block_load kind mut field)) [v] = Some r ->
  ∃ (tag : Z) (fields : list value),
    block_of statics v = Some (tag, fields)
    ∧ match access_tag kind with
      | Or_unknown.Known expected => tag = expected
      | Or_unknown.Unknown => True
      end
    ∧ nth_error fields (Z.to_nat field) = Some r.
Proof.
  rewrite eval_prim_unary. simpl. unfold eval_block_load.
  destruct kind as [tag size field_kind].
  destruct (block_of statics v) as [[block_tag fields] | ] eqn:Hblock;
    [ | discriminate].
  destruct
    (known_is tag block_tag && known_is size (Z.of_nat (length fields))
     && (0 <=? field))
    eqn:Hcondition;
    [ | discriminate].
  apply andb_prop in Hcondition. destruct Hcondition as [Hcondition _].
  apply andb_prop in Hcondition. destruct Hcondition as [Htag _].
  destruct (nth_error fields (Z.to_nat field)) as [loaded | ] eqn:Hnth;
    [ | discriminate].
  intros Hr. exists block_tag, fields. split; [reflexivity | ]. split.
  - destruct tag as [expected | ]; cbn in Htag |- *; [ | exact I].
    symmetry. exact (proj1 (Z.eqb_eq _ _) Htag).
  - destruct field_kind.
    + destruct (kind_eqb (kind_of_value loaded) Value); [ | discriminate].
      injection Hr as <-. exact Hnth.
    + destruct (is_tagged_immediate loaded); [ | discriminate].
      injection Hr as <-. exact Hnth.
Qed.

Theorem load_has_shape : load_has_shape_statement.
Proof.
  intros statics hp hp' rd rd' vars kind mut field arg x shape r Hshape
    Hblock Hexec.
  unfold block_load in Hexec.
  destruct (unary_prim_exec statics hp hp' rd rd' vars _ arg r Hexec)
    as (v & Hv & -> & -> & [[_ Hprim] | (l & c & Hl & _)]).
  2: { exfalso. exact (proj1 (Hblock v Hv) l Hl). }
  split; [reflexivity | ]. split; [reflexivity | ].
  exists v. split; [exact Hv | ]. intros valuation Hx.
  destruct (load_of_a_block statics kind mut field v r Hprim)
    as (tag & fields & Hb & Htag & Hnth).
  unfold load_shape in Hshape.
  apply
    (proj2
       (immutable_block_with_size_at_least_satisfied statics valuation v
          (access_tag kind) (S (Z.to_nat field)) (Scannable Value_only) x
          shape Hshape)).
  exists tag, fields. split; [exact Hb | ]. split; [exact Htag | ]. split.
  - change (Z.to_nat field < length fields)%nat.
    apply (proj1 (nth_error_Some fields (Z.to_nat field))).
    rewrite Hnth. discriminate.
  - split; [exact (proj2 (Hblock v Hv) tag fields Hb) | ].
    exists r. split; [exact Hnth | exact Hx].
Qed.
