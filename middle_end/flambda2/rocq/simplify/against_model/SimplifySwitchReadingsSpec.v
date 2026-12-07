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


(* The readings of a [Switch], for the theorems about [simplify_switch]
   and [rebuild_switch]: readings of the [Switch] given to Simplify and of
   the data of a [Switch] that the way down makes. Each arm has an
   [Apply_cont], with readings given by [apply_cont_reads]
   (SimplifyExprReadingsSpec.v). README.md explains the terms reading,
   contract, model and Rocq text of Simplify.

   Section 1 is the record [switch_readings], which gives readings of what
   Rocq cannot define: the compiler's numbers ([Target_ocaml_int.t]), its
   maps from them, a [Switch] and an arm, which are declared names without
   a text. Each field is a function, so it gives a value one reading; the
   contracts in SimplifySwitchContractsSpec.v constrain these readings.
   Sections 2 and 3 define, from it, the readings of a [Switch] and of the
   data of the way down. This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage.
From OxCamlFlambda2Types Require FlambdaTypingEnv
  FlambdaTypingEnvRefinementSpec.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Apply_cont_expr Flambda Removed_operations Simple
  Simplified_expr Switch_arm Target_ocaml_int.
From SimplifyAgainstModel Require Export SimplifyExprReadingsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What is given                                                         *)
(* ======================================================================== *)

Record switch_readings : Type := {
  (* The integer of a number of the compiler. The contracts require the
     integers of successive keys in the list of bindings to increase
     strictly. *)
  ti_value : Simplify.decl.Target_ocaml_int.t -> Z;
  (* The bindings of a map from numbers, in the increasing order of the
     numbers. The contracts on [fold], [filter_map], [get_singleton] and
     [cardinal] use this list. *)
  ti_bindings :
    forall A : Type,
      Simplify.decl.Target_ocaml_int.Map.t A ->
      list (Simplify.decl.Target_ocaml_int.t * A);
  (* The scrutinee and the arms of a [Switch], the parts that the model has.
     Each getter of [Switch] is assumed to return its part if it returns. *)
  switch_parts :
    Simplify.decl.Flambda.Switch.t ->
    (Simplify.decl.Simple.t
     * Simplify.decl.Target_ocaml_int.Map.t
         Simplify.decl.Switch_arm.t)%type;
  (* The [Apply_cont] of an arm, which [Switch_arm.action] is assumed to
     return if it returns. *)
  arm_action :
    Simplify.decl.Switch_arm.t -> Simplify.decl.Apply_cont_expr.t
}.

(* ======================================================================== *)
(* 2. What is defined: a [Switch]                                           *)
(* ======================================================================== *)

(* The arms of a [Switch] have the model's list of arms [arms_m] as a
   reading: the same numbers in the same order, and the [Apply_cont] of each
   arm has the model's corresponding [Apply_cont] as a reading. *)
Definition arms_read (R : readings) (X : expr_readings)
    (S : switch_readings)
    (arms : list (Simplify.decl.Target_ocaml_int.t
                  * Simplify.decl.Switch_arm.t))
    (arms_m : list (Z * FlambdaApplyContExpr.apply_cont)) : Prop :=
  Forall2
    (fun arm arm_m =>
       ti_value S (fst arm) = fst arm_m
       /\ apply_cont_reads R X (arm_action S (snd arm)) (snd arm_m))
    arms arms_m.

(* A [Switch] has the model's [Switch s_m arms_m] as a reading. Its
   debugging information and the annotations of its arms play no part. *)
Definition switch_reads (R : readings) (X : expr_readings)
    (S : switch_readings) (sw : Simplify.decl.Flambda.Switch.t)
    (s_m : FlambdaIdentifiers.simple)
    (arms_m : list (Z * FlambdaApplyContExpr.apply_cont)) : Prop :=
  let '(scrutinee, arms) := switch_parts S sw in
  simple_reads R scrutinee s_m
  /\ arms_read R X S (ti_bindings S _ arms) arms_m.

(* ======================================================================== *)
(* 3. What is defined: the data of the way down                             *)
(* ======================================================================== *)

(* An arm of the data with the number [i_m]: its environment has [tenv_i] as
   a reading, and its [Apply_cont] has as a reading [ac_m] with each argument
   replaced by its canonical element in [tenv_i] ([canonical_in_terms]). *)
Definition data_arm_reads (R : readings) (X : expr_readings)
    (S : switch_readings)
    (arm : Simplify.decl.Target_ocaml_int.t
           * Simplify.decl.Simplified_expr.arms_tuple)
    (i_m : Z) (ac_m : FlambdaApplyContExpr.apply_cont)
    (tenv_i : FlambdaTypingEnv.Typing_env.t) : Prop :=
  ti_value S (fst arm) = i_m
  /\ match snd arm with
     | Simplify.decl.Simplified_expr.Arms_tuple action _ _ _ env_i =>
       env_reads R env_i tenv_i
       /\ exists ac_m' : FlambdaApplyContExpr.apply_cont,
            apply_cont_reads R X action ac_m'
            /\ FlambdaApplyContExpr.ac_continuation ac_m'
               = FlambdaApplyContExpr.ac_continuation ac_m
            /\ FlambdaApplyContExpr.ac_trap_action ac_m'
               = FlambdaApplyContExpr.ac_trap_action ac_m
            /\ Forall2
                 (FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv_i)
                 (FlambdaApplyContExpr.ac_args ac_m) (FlambdaApplyContExpr.ac_args ac_m')
     end.

(* The data of a [Switch]: its scrutinee has the reading [c_m], its typing
   environment before the [Switch] has [tenv] as a reading, and its arms, in
   the order of the map, have the readings [kept] of [data_arm_reads]. *)
Definition switch_data_reads (R : readings) (X : expr_readings)
    (S : switch_readings) (tenv : FlambdaTypingEnv.Typing_env.t)
    (data : Simplify.decl.Simplified_expr.simplified_switch_)
    (c_m : FlambdaIdentifiers.simple)
    (kept : list (Z * FlambdaApplyContExpr.apply_cont
                  * FlambdaTypingEnv.Typing_env.t)) : Prop :=
  simple_reads R (Simplify.decl.Simplified_expr.scrutinee data) c_m
  /\ env_reads R
       (Simplify.decl.Simplified_expr.typing_env_before_switch data) tenv
  /\ Forall2
       (fun arm kept_arm =>
          let '(i_m, ac_m, tenv_i) := kept_arm in
          data_arm_reads R X S arm i_m ac_m tenv_i)
       (ti_bindings S _ (Simplify.decl.Simplified_expr.arms data)) kept.

(* The simplified expression is a [Switch] with the data [data], and
   nothing around it. *)
Definition is_simplified_switch (X : expr_readings)
    (se : Simplify.decl.Simplified_expr.t)
    (data : Simplify.decl.Simplified_expr.simplified_switch_) : Prop :=
  exists (removed : Simplify.decl.Removed_operations.t) (is_cold : bool),
    se_parts X se
    = (Simplify.decl.Simplified_expr.Simplified_terminator,
       Simplify.decl.Simplified_expr.Simplified_switch data, removed,
       is_cold).
