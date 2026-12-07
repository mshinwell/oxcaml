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

(* The meet of two code ids, by the code age relation of the environment.

   This file is to be reviewed: the statements, which are about
   [meet_code_id] of FlambdaMeet.v. The proofs are in
   FlambdaMeetCodeAgeProofs.v, which needs no review.

   [meet_code_id] is the compiler's function of that name
   (types/meet_and_n_way_join.ml). The code age relation of the
   environment, [Meet_env.code_age_relation], links a code id to the one
   that it is a newer version of. [meet_code_id] asks
   [Code_age_relation.meet] (FlambdaCodeAgeRelation.v) which of the two
   code ids is the newer. Here [id] is at or above [id'] when
   [same_or_newer rel id id'] holds (FlambdaCodeAgeRelationSpec.v): [id] is
   [id'] or a newer version of it. The model has one compilation unit, and
   a function type of the model stands only for closures of the very code
   id that it names (discrepancy T4-4).

   The statements say:
   - of every relation: an answer that is not bottom keeps the environment
     given, is one of the inputs and is at or above both; an answer that is
     bottom entails that neither code id is at or above the other;
   - of a relation that is [well_formed] (following it from a code id never
     comes back to that code id): two different code ids give the newer
     input if one is a newer version of the other, and bottom otherwise;
     there is always an answer, and a code id at or above both
     inputs is at or above it;
   - of two code ids to which the relation gives no older version, as in
     the empty relation of [Typing_env.create]: both inputs if they are
     equal, bottom otherwise. An example ends the file. *)

From Stdlib Require Import PArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic.
From OxCamlFlambda2 Require Import FlambdaTermLanguage
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaCodeAgeRelation FlambdaCodeAgeRelationSpec FlambdaTypingEnv
  FlambdaMeetEnv FlambdaMeet.
Import ListNotations.

(* ======================================================================== *)
(* What an answer says                                                      *)
(* ======================================================================== *)

(* The meet of a code id with itself answers both inputs. *)
Definition meet_code_id_same_statement : Prop :=
  ∀ (menv : Meet_env.t) (id : code_id),
    meet_code_id menv id id = Some (Meet_result.Ok Both_inputs menv).

(* An answer that is not bottom keeps the environment given. The answer
   [Both_inputs] entails that the code ids are the same; [Left_input] or
   [Right_input] entails that they differ and that this input is at or
   above the other. *)
Definition meet_code_id_ok_statement : Prop :=
  ∀ (menv menv' : Meet_env.t) (id1 id2 : code_id)
    (r : meet_return_value code_id),
    meet_code_id menv id1 id2 = Some (Meet_result.Ok r menv') ->
    menv' = menv
    ∧ ((r = Both_inputs ∧ id1 = id2)
       ∨ (r = Left_input
          ∧ id1 <> id2
          ∧ same_or_newer (Meet_env.code_age_relation menv) id1 id2)
       ∨ (r = Right_input
          ∧ id1 <> id2
          ∧ same_or_newer (Meet_env.code_age_relation menv) id2 id1)).

(* An answer that is bottom entails that neither code id is at or above
   the other. *)
Definition meet_code_id_bottom_statement : Prop :=
  ∀ (menv : Meet_env.t) (id1 id2 : code_id) (r : meet_return_value unit),
    meet_code_id menv id1 id2 = Some (Meet_result.Bottom r) ->
    ~ same_or_newer (Meet_env.code_age_relation menv) id1 id2
    ∧ ~ same_or_newer (Meet_env.code_age_relation menv) id2 id1.

(* The code id answered is at or above both inputs: no code is gained. *)
Definition meet_code_id_newer_statement : Prop :=
  ∀ (menv menv' : Meet_env.t) (id1 id2 : code_id)
    (r : meet_return_value code_id),
    meet_code_id menv id1 id2 = Some (Meet_result.Ok r menv') ->
    same_or_newer (Meet_env.code_age_relation menv)
      (extract_value r id1 id2) id1
    ∧ same_or_newer (Meet_env.code_age_relation menv)
        (extract_value r id1 id2) id2.

(* ======================================================================== *)
(* Which answer there is, on a well-formed relation                         *)
(* ======================================================================== *)

(* Where the left code id is a newer version of the right one, the answer
   is the left input. *)
Definition meet_code_id_left_statement : Prop :=
  ∀ (menv : Meet_env.t) (id1 id2 : code_id),
    (* CR-someday mshinwell: This premise, and the same premise of the four
       statements below, leave out relations with a cycle. On such a
       relation [meet_code_id] may run out of steps and answer [None], where
       the compiler's function need not return, and it may answer the right
       input where the left code id is a newer version of the right one. *)
    well_formed (Meet_env.code_age_relation menv) ->
    id1 <> id2 ->
    same_or_newer (Meet_env.code_age_relation menv) id1 id2 ->
    meet_code_id menv id1 id2 = Some (Meet_result.Ok Left_input menv).

(* Where the right code id is a newer version of the left one, the
   answer is the right input. *)
Definition meet_code_id_right_statement : Prop :=
  ∀ (menv : Meet_env.t) (id1 id2 : code_id),
    well_formed (Meet_env.code_age_relation menv) ->
    id1 <> id2 ->
    same_or_newer (Meet_env.code_age_relation menv) id2 id1 ->
    meet_code_id menv id1 id2 = Some (Meet_result.Ok Right_input menv).

(* Where neither code id is at or above the other, the answer is bottom. *)
Definition meet_code_id_unrelated_statement : Prop :=
  ∀ (menv : Meet_env.t) (id1 id2 : code_id),
    well_formed (Meet_env.code_age_relation menv) ->
    ~ same_or_newer (Meet_env.code_age_relation menv) id1 id2 ->
    ~ same_or_newer (Meet_env.code_age_relation menv) id2 id1 ->
    meet_code_id menv id1 id2 = Some (Meet_result.Bottom (New_result tt)).

(* There is always an answer. *)
Definition meet_code_id_answers_statement : Prop :=
  ∀ (menv : Meet_env.t) (id1 id2 : code_id),
    well_formed (Meet_env.code_age_relation menv) ->
    ∃ result : Meet_result.t code_id,
      meet_code_id menv id1 id2 = Some result.

(* No code is lost: a code id that is at or above both inputs is at or
   above the code id answered, and the answer is not bottom. *)
Definition meet_code_id_no_code_lost_statement : Prop :=
  ∀ (menv : Meet_env.t) (id1 id2 code : code_id),
    well_formed (Meet_env.code_age_relation menv) ->
    same_or_newer (Meet_env.code_age_relation menv) code id1 ->
    same_or_newer (Meet_env.code_age_relation menv) code id2 ->
    ∃ r : meet_return_value code_id,
      meet_code_id menv id1 id2 = Some (Meet_result.Ok r menv)
      ∧ same_or_newer (Meet_env.code_age_relation menv) code
          (extract_value r id1 id2).

(* ======================================================================== *)
(* Where the relation has no link                                           *)
(* ======================================================================== *)

(* For two code ids to which the relation gives no older version, the
   answer is both inputs if they are equal, and bottom otherwise. *)
Definition meet_code_id_no_link_statement : Prop :=
  ∀ (menv : Meet_env.t) (id1 id2 : code_id),
    Code_age_relation.get_older_version_of (Meet_env.code_age_relation menv)
      id1
    = None ->
    Code_age_relation.get_older_version_of (Meet_env.code_age_relation menv)
      id2
    = None ->
    meet_code_id menv id1 id2
    = Some
        (if Pos.eqb id1 id2
         then Meet_result.Ok Both_inputs menv
         else Meet_result.Bottom (New_result tt)).

(* ======================================================================== *)
(* An example                                                               *)
(* ======================================================================== *)

(* Here code 2 and code 3 are newer versions of code 1, and code 4 of
   code 2. [Typing_env.add_to_code_age_relation], by which Simplify adds a
   link, adds the links; they are data of the relation and define no code. *)
Definition code_age_example_env : Meet_env.t :=
  Meet_env.create
    (Typing_env.add_to_code_age_relation
       (Typing_env.add_to_code_age_relation
          (Typing_env.add_to_code_age_relation Typing_env.create 2%positive
             (Some 1%positive))
          3%positive (Some 1%positive))
       4%positive (Some 2%positive)).

(* The relation is well-formed. The meet of code 4 with code 1, two
   links below it, answers code 4 on either side. The meet of code 4 with
   code 3, neither at or above the other, is bottom. *)
Definition meet_code_id_example_statement : Prop :=
  well_formed (Meet_env.code_age_relation code_age_example_env)
  ∧ meet_code_id code_age_example_env 4%positive 1%positive
    = Some (Meet_result.Ok Left_input code_age_example_env)
  ∧ meet_code_id code_age_example_env 1%positive 4%positive
    = Some (Meet_result.Ok Right_input code_age_example_env)
  ∧ meet_code_id code_age_example_env 4%positive 3%positive
    = Some (Meet_result.Bottom (New_result tt)).
