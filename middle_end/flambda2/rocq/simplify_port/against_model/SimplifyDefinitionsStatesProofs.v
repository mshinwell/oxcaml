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


(* THE PROOFS OF THE STATEMENTS OF SimplifyDefinitionsStatesSpec.v.
   1. The reading of a bound variable from the states after one state:
      its instance over a machine is the form of the states.
   2. The nest of the definition: its form over a machine, at the
      machine of the text and the codes of the declared types, is the
      form of the states, for whatever is said of the environment
      answered. Level by level, by the statement of
      SimplifyStatesProofs.v that carries [later_ok] over a machine to
      the form over the monad.
   3. The five fields of the form before give the one field of the
      definition, in the form of the states: by the same statement
      over every machine (SimplifyDefinitionsMachineProofs.v), carried
      over by 2.
   4. The two equivalences of the groups, field by field.
   NOTHING HERE IS PROVED OF THE COMPILER: a field is a claim, and an
   equivalence is of two ways of writing it.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyMachineReadingsSpec SimplifyDefinitionsMachineSpec
  SimplifyDefinitionsMachineProofs SimplifyDefinitionsStatesSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The bound variable                                                    *)
(* ======================================================================== *)

Theorem var_reads_after_iff : port_bound_variable_reads_after_iff_statement.
Proof.
  intros St Vs s0 x x_m.
  pose (cx := dcode_of SimplifyPort.decl.Bound_var.t).
  unfold port_bound_variable_reads, gbound_variable_reads,
    bound_variable_reads_after.
  split.
  - intros [H1 H2]. split.
    + exact
        (proj2
           (port_later_ok_iff St s0 cx _ x _ _ _ (fun _ _ _ => iff_refl _))
           H1).
    + exact
        (proj2
           (port_later_ok_iff St s0 cx _ x _ _ _ (fun _ _ _ => iff_refl _))
           H2).
  - intros [H1 H2]. split.
    + exact
        (proj1
           (port_later_ok_iff St s0 cx _ x _ _ _ (fun _ _ _ => iff_refl _))
           H1).
    + exact
        (proj1
           (port_later_ok_iff St s0 cx _ x _ _ _ (fun _ _ _ => iff_refl _))
           H2).
Qed.

(* ======================================================================== *)
(* 2. The nest of the definition                                            *)
(* ======================================================================== *)

Lemma port_definition_nest_iff (St : states) (Rs : ocaml_state -> readings)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (says :
       ocaml_state -> T.Typing_env.t -> Typing_env.t -> variable ->
       flambda_kind -> Prop) :
  definition_nest St Rs Vs kind_of says
  <-> gdefinition_nest opaque0 El_o0 opaque1 El_o1 port_machine St
        (dcode_of T.Typing_env.t) (dcode_of SimplifyPort.decl.Bound_var.t)
        (dcode_of SimplifyPort.decl.Bound_name.t) (dcode_of K.t)
        (fun s => port_readings (Rs s)) Vs kind_of
        SimplifyPort.decl.Name_mode.normal SimplifyPort.decl.Bound_var.var
        SimplifyPort.decl.Bound_var.name_mode
        SimplifyPort.decl.Bound_name.create_var T.Typing_env.add_definition
        says.
Proof.
  pose (c_bv := dcode_of SimplifyPort.decl.Bound_var.t).
  pose
    (c_in :=
       dcode_of (T.Typing_env.t * SimplifyPort.decl.Bound_name.t * K.t)).
  unfold definition_nest, gdefinition_nest. split.
  - intros H te x k tenv x_m s0 Hbv.
    exact
      (proj1
         (port_later_ok_iff St s0 c_bv _ x _ _ _
            (fun _ the_name s1 =>
               port_later_ok_iff St s1 c_in _ (te, the_name, k) _ _ _
                 (fun _ _ _ => iff_refl _)))
         (H te x k tenv x_m s0
            (proj1 (var_reads_after_iff St Vs s0 x x_m)
               Hbv))).
  - intros H te x k tenv x_m s0 Hbv.
    exact
      (proj2
         (port_later_ok_iff St s0 c_bv _ x _ _ _
            (fun _ the_name s1 =>
               port_later_ok_iff St s1 c_in _ (te, the_name, k) _ _ _
                 (fun _ _ _ => iff_refl _)))
         (H te x k tenv x_m s0
            (proj2 (var_reads_after_iff St Vs s0 x x_m)
               Hbv))).
Qed.

(* ======================================================================== *)
(* 3. The five fields of the form before give the one field                 *)
(* ======================================================================== *)

Theorem definition_five_give_joined : definition_five_give_joined_statement.
Proof.
  intros St Rs Vs kind_of Hr H1 H2 H3 H4.
  exact
    (proj2 (port_definition_nest_iff St Rs Vs kind_of _)
       (gfive_give_joined opaque0 El_o0 opaque1 El_o1 port_machine St
          (dcode_of T.Typing_env.t) (dcode_of SimplifyPort.decl.Bound_var.t)
          (dcode_of SimplifyPort.decl.Bound_name.t) (dcode_of K.t) _ _ _ _ _
          (fun s => port_readings (Rs s)) Vs kind_of
          SimplifyPort.decl.Name_mode.normal SimplifyPort.decl.Bound_var.var
          SimplifyPort.decl.Bound_var.name_mode
          SimplifyPort.decl.Bound_name.create_var
          T.Typing_env.add_definition
          (proj1 (port_definition_nest_iff St Rs Vs kind_of _) Hr)
          (proj1 (port_definition_nest_iff St Rs Vs kind_of _) H1)
          (proj1 (port_definition_nest_iff St Rs Vs kind_of _) H2)
          (proj1 (port_definition_nest_iff St Rs Vs kind_of _) H3)
          (proj1 (port_definition_nest_iff St Rs Vs kind_of _) H4))).
Qed.

(* ======================================================================== *)
(* 4. The two groups                                                        *)
(* ======================================================================== *)

Theorem port_definitions_claims_iff : port_definitions_claims_iff_statement.
Proof.
  intros St Rs Vs kind_of. unfold port_definitions_claims.
  pose
    (c_vu :=
       dcode_of
         (SimplifyPort.decl.Variable_.t
          * SimplifyPort.decl.Flambda_debug_uid.t)).
  split.
  - intros [H2 H4]. constructor.
    + intros v uid.
      exact
        (proj2
           (port_if_returns_ok_iff St c_vu _ (v, uid) _ _ _
              (fun s x s' =>
                 iff_sym
                   (var_reads_after_iff St Vs s' x
                      (Vs s v))))
           (H2 v uid)).
    + exact (proj2 (port_definition_nest_iff St Rs Vs kind_of _) H4).
  - intros [H2 H4]. constructor.
    + intros v uid.
      exact
        (proj1
           (port_if_returns_ok_iff St c_vu _ (v, uid) _ _ _
              (fun s x s' =>
                 iff_sym
                   (var_reads_after_iff St Vs s' x
                      (Vs s v))))
           (H2 v uid)).
    + exact (proj1 (port_definition_nest_iff St Rs Vs kind_of _) H4).
Qed.

Theorem port_result_flags_claims_iff : port_result_flags_claims_iff_statement.
Proof.
  intro St. unfold port_result_flags_claims.
  pose (c_res := dcode_of (Named.t * bool * DA.t)).
  pose
    (c_unk :=
       dcode_of (DA.t * SimplifyPort.decl.Bound_var.t * K.t * Named.t)).
  split.
  - intros [H1 H2]. constructor.
    + intros term try_reify dacc.
      exact
        (proj2
           (port_if_returns_ok_iff St c_res _ (term, try_reify, dacc) _ _ _
              (fun _ _ _ => iff_refl _))
           (H1 term try_reify dacc)).
    + intros dacc x kind term.
      exact
        (proj2
           (port_if_returns_ok_iff St c_unk _ (dacc, x, kind, term) _ _ _
              (fun _ _ _ => iff_refl _))
           (H2 dacc x kind term)).
  - intros [H1 H2]. constructor.
    + intros term try_reify dacc.
      exact
        (proj1
           (port_if_returns_ok_iff St c_res _ (term, try_reify, dacc) _ _ _
              (fun _ _ _ => iff_refl _))
           (H1 term try_reify dacc)).
    + intros dacc x kind term.
      exact
        (proj1
           (port_if_returns_ok_iff St c_unk _ (dacc, x, kind, term) _ _ _
              (fun _ _ _ => iff_refl _))
           (H2 dacc x kind term)).
Qed.
