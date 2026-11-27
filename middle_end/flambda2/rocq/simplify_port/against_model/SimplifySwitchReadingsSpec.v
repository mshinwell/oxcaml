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


(* THE READINGS OF A [Switch], for the theorems about [simplify_switch]
   and [rebuild_switch] of Simplify: of the [Switch] that Simplify is
   given and of the data of a [Switch] that its way down makes. They
   continue SimplifyReadingsSpec.v and SimplifyExprReadingsSpec.v and
   change nothing of them; an arm is an [Apply_cont], read by
   [apply_cont_reads] of SimplifyExprReadingsSpec.v.

   1. THE RECORD [switch_readings] holds what Rocq cannot define: the
      numbers of the compiler ([Target_ocaml_int.t]), its maps from
      them, a [Switch] and an arm are declared names here, without a
      text.
   2. DEFINED from it: the reading of a [Switch] as the model's
      scrutinee and list of arms, and of the arms of the data of the
      way down.

   A field that reads nothing. Each field is a FUNCTION, which reads a
   value as one thing at most. Each field says below what follows if
   it reads too little.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel.
From OxCamlFlambda2Types Require FlambdaTypingEnv
  FlambdaTypingEnvRefinementSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Apply_cont_expr Flambda Removed_operations Simple
  Simplified_expr Switch_arm Target_ocaml_int.
From SimplifyPortAgainstModel Require Export SimplifyExprReadingsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What is given                                                         *)
(* ======================================================================== *)

Record switch_readings : Type := {
  (* A number of the compiler, as an integer. If two numbers read as
     one, the claim that the map has one arm for each number is
     false. *)
  ti_value : SimplifyPort.decl.Target_ocaml_int.t -> Z;
  (* What a map from numbers holds, as the list of its bindings in the
     order of its fold, which is the increasing order of the numbers.
     If it holds nothing, the claims of [fold], [filter_map],
     [get_singleton] and [cardinal] are false. *)
  ti_bindings :
    forall A : Type,
      SimplifyPort.decl.Target_ocaml_int.Map.t A ->
      list (SimplifyPort.decl.Target_ocaml_int.t * A);
  (* The parts of a [Switch] that the model has: the scrutinee and the
     arms. If they are wrong, the claims of the getters of [Switch] are
     false. *)
  switch_parts :
    SimplifyPort.decl.Flambda.Switch.t ->
    (SimplifyPort.decl.Simple.t
     * SimplifyPort.decl.Target_ocaml_int.Map.t
         SimplifyPort.decl.Switch_arm.t)%type;
  (* The [Apply_cont] of an arm. If it is wrong, the claim of
     [Switch_arm.action] is false. *)
  arm_action :
    SimplifyPort.decl.Switch_arm.t -> SimplifyPort.decl.Apply_cont_expr.t
}.

(* ======================================================================== *)
(* 2. What is defined: a [Switch]                                           *)
(* ======================================================================== *)

(* The arms of a [Switch] read as the model's list of arms: the same
   numbers in the same order, each [Apply_cont] read as the model's. *)
Definition arms_read (R : readings) (X : expr_readings)
    (S : switch_readings)
    (arms : list (SimplifyPort.decl.Target_ocaml_int.t
                  * SimplifyPort.decl.Switch_arm.t))
    (arms_m : list (Z * FlambdaModel.apply_cont)) : Prop :=
  Forall2
    (fun arm arm_m =>
       ti_value S (fst arm) = fst arm_m
       /\ apply_cont_reads R X (arm_action S (snd arm)) (snd arm_m))
    arms arms_m.

(* A [Switch] reads as the model's [Switch s_m arms_m]. Its debugging
   information is not read, nor are the annotations of its arms. *)
Definition switch_reads (R : readings) (X : expr_readings)
    (S : switch_readings) (sw : SimplifyPort.decl.Flambda.Switch.t)
    (s_m : FlambdaModel.simple)
    (arms_m : list (Z * FlambdaModel.apply_cont)) : Prop :=
  let '(scrutinee, arms) := switch_parts S sw in
  simple_reads R scrutinee s_m
  /\ arms_read R X S (ti_bindings S _ arms) arms_m.

(* ======================================================================== *)
(* 3. What is defined: the data of the way down                             *)
(* ======================================================================== *)

(* An arm of the data: its [Apply_cont] reads as the model's [ac_m'],
   which is [ac_m] with each argument put as the canonical element that
   the environment of the arm, read as [tenv_i], answers for it; and
   that environment reads as [tenv_i]. The annotations, the rewrite id
   and the arity are not read here. *)
Definition data_arm_reads (R : readings) (X : expr_readings)
    (S : switch_readings)
    (arm : SimplifyPort.decl.Target_ocaml_int.t
           * SimplifyPort.decl.Simplified_expr.arms_tuple)
    (i_m : Z) (ac_m : FlambdaModel.apply_cont)
    (tenv_i : FlambdaTypingEnv.Typing_env.t) : Prop :=
  ti_value S (fst arm) = i_m
  /\ match snd arm with
     | SimplifyPort.decl.Simplified_expr.Arms_tuple action _ _ _ env_i =>
       env_reads R env_i tenv_i
       /\ exists ac_m' : FlambdaModel.apply_cont,
            apply_cont_reads R X action ac_m'
            /\ FlambdaModel.ac_continuation ac_m'
               = FlambdaModel.ac_continuation ac_m
            /\ FlambdaModel.ac_trap_action ac_m'
               = FlambdaModel.ac_trap_action ac_m
            /\ Forall2
                 (FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv_i)
                 (FlambdaModel.ac_args ac_m) (FlambdaModel.ac_args ac_m')
     end.

(* The data of a [Switch] read as the model's: its scrutinee reads as
   [c_m], its typing environment before the [Switch] as [tenv], and
   its arms, in the order of the map, as [kept]: for each, the number,
   the model's arm whose [Apply_cont] it is, and the environment of the
   arm. What the arms of [kept] are among the arms of the [Switch], and
   what the environment of an arm says, is for the statements. *)
Definition switch_data_reads (R : readings) (X : expr_readings)
    (S : switch_readings) (tenv : FlambdaTypingEnv.Typing_env.t)
    (data : SimplifyPort.decl.Simplified_expr.simplified_switch_)
    (c_m : FlambdaModel.simple)
    (kept : list (Z * FlambdaModel.apply_cont
                  * FlambdaTypingEnv.Typing_env.t)) : Prop :=
  simple_reads R (SimplifyPort.decl.Simplified_expr.scrutinee data) c_m
  /\ env_reads R
       (SimplifyPort.decl.Simplified_expr.typing_env_before_switch data) tenv
  /\ Forall2
       (fun arm kept_arm =>
          let '(i_m, ac_m, tenv_i) := kept_arm in
          data_arm_reads R X S arm i_m ac_m tenv_i)
       (ti_bindings S _ (SimplifyPort.decl.Simplified_expr.arms data)) kept.

(* The simplified expression is a [Switch] and nothing around it, with
   the data [data]. *)
Definition is_simplified_switch (X : expr_readings)
    (se : SimplifyPort.decl.Simplified_expr.t)
    (data : SimplifyPort.decl.Simplified_expr.simplified_switch_) : Prop :=
  exists (removed : SimplifyPort.decl.Removed_operations.t) (is_cold : bool),
    se_parts X se
    = (SimplifyPort.decl.Simplified_expr.Simplified_terminator,
       SimplifyPort.decl.Simplified_expr.Simplified_switch data, removed,
       is_cold).
