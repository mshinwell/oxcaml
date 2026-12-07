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


(* This file defines [switches], a group of contracts for the theorems
   about [simplify_switch] and [rebuild_switch]. On the way down, the
   other premises include groups from SimplifyContractsSpec.v,
   SimplifyExprContractsSpec.v, SimplifySimpleContractsSpec.v and
   SimplifyAccumulatorContractsSpec.v. The group uses the readings of
   SimplifySwitchReadingsSpec.v. README.md explains the terms reading,
   contract, declared function and Rocq text of Simplify.

   The fields are unproved claims. Most say that a declared function runs
   as its Rocq text ([runs_as_text]), that a getter answers the part that
   the reading gives, or that a map from numbers behaves as the list of
   bindings that [ti_bindings] gives. In the citations, the OCaml source is
   under middle_end/flambda2/ or stdlib/ of the tree, and the Rocq text
   under simplify/. This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List Sorting.
From OxCamlFlambda2 Require FlambdaTermLanguage.
From OxCamlFlambda2Types Require FlambdaTypeGrammar.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_simple Simplify.Simplify_apply_cont_expr.
Require Simplify.env.Downwards_acc Simplify.env.Downwards_env.
From Simplify.decl Require Apply_cont_expr Are_lifting_conts
  Continuation Downwards_acc Downwards_env Flambda Flambda2_types
  Name_mode Removed_operations Simple Simplified_expr Simplify_apply_cont_expr
  Simplify_common Simplify_simple Switch_arm Target_ocaml_int.
From SimplifyAgainstModel Require Export SimplifyExprContractsSpec
  SimplifySwitchReadingsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* 1. What is defined                                                       *)
(* ======================================================================== *)

(* [filtered_as P l l']: [l'] is [l] with each binding [(i, a)], in
   order, kept with a value [b] where [P i a (Some b)] holds, or dropped
   where [P i a None] holds. It describes what [filter_map] answers. *)
Inductive filtered_as {K A B : Type} (P : K -> A -> option B -> Prop)
    : list (K * A) -> list (K * B) -> Prop :=
  | filtered_nil : filtered_as P [] []
  | filtered_keep (i : K) (a : A) (b : B) (l : list (K * A))
      (l' : list (K * B)) :
      P i a (Some b) -> filtered_as P l l' ->
      filtered_as P ((i, a) :: l) ((i, b) :: l')
  | filtered_drop (i : K) (a : A) (l : list (K * A)) (l' : list (K * B)) :
      P i a None -> filtered_as P l l' -> filtered_as P ((i, a) :: l) l'.

(* The fold of a list of bindings in the monad: the function is applied
   to each binding in turn, from the first. *)
Fixpoint fold_bindings {K A B : Type} (f : K -> A -> B -> M B)
    (l : list (K * A)) (acc : B) {struct l} : M B :=
  match l with
  | [] => ret acc
  | (i, a) :: l => bind (f i a acc) (fun acc' => fold_bindings f l acc')
  end.

(* ======================================================================== *)
(* 2. The group                                                             *)
(* ======================================================================== *)

Record switches (R : readings) (X : expr_readings) (S : switch_readings)
    : Prop := {
  (* The declared [Simplify_simple.simplify_simple] runs as its text
     (Simplify_simple.v 74 to 83, with 48 to 71;
     simplify/simplify_simple.ml 22 to 45). *)
  text_simplify_simple :
    forall (dacc : DA.t) (s : Simplify.decl.Simple.t)
      (mode : Simplify.decl.Name_mode.t),
      runs_as_text
        (Simplify.decl.Simplify_simple.simplify_simple dacc s mode)
        (fun p => p)
        (Simplify.Simplify_simple.simplify_simple dacc s mode);
  (* The declared [Simplify_apply_cont_expr.simplify_apply_cont] runs as
     its text at every [down_to_up] (Simplify_apply_cont_expr.v 243 to 277;
     simplify/simplify_apply_cont_expr.ml). *)
  text_simplify_apply_cont :
    forall (dacc : DA.t) (ac : Simplify.decl.Apply_cont_expr.t)
      (down_to_up :
         Simplify.decl.Simplify_common.down_to_up
           Simplify.decl.Simplified_expr.t),
      runs_as_text
        (Simplify.decl.Simplify_apply_cont_expr.simplify_apply_cont dacc
           ac down_to_up)
        (fun p => p)
        (Simplify.Simplify_apply_cont_expr.simplify_apply_cont dacc ac
           down_to_up);
  (* [DA.with_denv] runs as its text (env/Downwards_acc.v 240 to 241;
     simplify/env/downwards_acc.ml 124). *)
  text_da_with_denv :
    forall (dacc : DA.t) (denv : Simplify.decl.Downwards_env.t),
      runs_as_text (Simplify.decl.Downwards_acc.with_denv dacc denv)
        (da_text X)
        (Simplify.env.Downwards_acc.with_denv (da_text X dacc) denv);
  (* [DA.with_are_lifting_conts] runs as its text (env/Downwards_acc.v 768
     to 770; simplify/env/downwards_acc.ml 288). *)
  text_da_with_are_lifting_conts :
    forall (dacc : DA.t) (a : Simplify.decl.Are_lifting_conts.t),
      runs_as_text
        (Simplify.decl.Downwards_acc.with_are_lifting_conts dacc a)
        (da_text X)
        (Simplify.env.Downwards_acc.with_are_lifting_conts
           (da_text X dacc) a);
  (* At every cost, [DA.decrease_continuation_lifting_budget] preserves
     the continuation uses given by [cue_of] when it returns
     (simplify/env/downwards_acc.ml 303 to 304 and 310 to 315). *)
  da_decrease_lifting_budget_uses :
    forall (dacc : DA.t) (cost : int),
      if_returns
        (Simplify.decl.Downwards_acc.decrease_continuation_lifting_budget
           dacc cost)
        (fun d => cue_of X d = cue_of X dacc);
  (* [DA.add_continuation_to_specialize] runs as its text
     (env/Downwards_acc.v 902 to 905; simplify/env/downwards_acc.ml 330 to
     334). *)
  text_da_add_continuation_to_specialize :
    forall (dacc : DA.t) (k : Simplify.decl.Continuation.t),
      runs_as_text
        (Simplify.decl.Downwards_acc.add_continuation_to_specialize dacc
           k)
        (da_text X)
        (Simplify.env.Downwards_acc.add_continuation_to_specialize
           (da_text X dacc) k);
  (* [DE.mark_as_cold] runs as its text (env/Downwards_env.v 2234 to 2238;
     simplify/env/downwards_env.ml 880). *)
  text_de_mark_as_cold :
    forall denv : Simplify.decl.Downwards_env.t,
      runs_as_text (Simplify.decl.Downwards_env.mark_as_cold denv)
        (de_text X)
        (Simplify.env.Downwards_env.mark_as_cold (de_text X denv));
  (* [Apply_cont.update_args ac args] answers an [Apply_cont] with the
     arguments [args] and the other parts of [ac] (terms/apply_cont_expr.ml
     150). *)
  ac_update_args :
    forall (ac : Simplify.decl.Apply_cont_expr.t)
      (args : list Simplify.decl.Simple.t),
      if_returns (Simplify.decl.Flambda.Apply_cont.update_args ac args)
        (fun ac' =>
           ac_parts X ac'
           = (fst (fst (ac_parts X ac)), args, snd (ac_parts X ac)));
  (* The getters of a [Switch] and of an arm answer the parts that
     [switch_parts] and [arm_action] give (terms/switch_expr.ml 113 and
     115; terms/switch_arm.ml 39). *)
  sw_get_scrutinee :
    forall sw : Simplify.decl.Flambda.Switch.t,
      if_returns (Simplify.decl.Flambda.Switch.scrutinee sw)
        (fun s => s = fst (switch_parts S sw));
  sw_get_arms :
    forall sw : Simplify.decl.Flambda.Switch.t,
      if_returns (Simplify.decl.Flambda.Switch.arms sw)
        (fun arms => arms = snd (switch_parts S sw));
  arm_get_action :
    forall arm : Simplify.decl.Switch_arm.t,
      if_returns (Simplify.decl.Switch_arm.action arm)
        (fun ac => ac = arm_action S arm);
  (* The bindings of a map from numbers are in strictly increasing order
     of [ti_value] of their numbers (stdlib/map.ml;
     numbers/target_ocaml_int.ml 277 to 286). *)
  ti_sorted :
    forall (A : Type) (m : Simplify.decl.Target_ocaml_int.Map.t A),
      StronglySorted (fun b1 b2 => ti_value S (fst b1) < ti_value S (fst b2))
        (ti_bindings S A m);
  (* [empty] has no binding (stdlib/map.ml 125). *)
  ti_empty :
    forall A : Type,
      ti_bindings S A Simplify.decl.Target_ocaml_int.Map.empty = [];
  (* [add] of a number greater than every number of the map puts its
     binding last (stdlib/map.ml, [add]). *)
  ti_add_last :
    forall (A : Type) (i : Simplify.decl.Target_ocaml_int.t) (a : A)
      (m : Simplify.decl.Target_ocaml_int.Map.t A),
      (forall b, In b (ti_bindings S A m) ->
         ti_value S (fst b) < ti_value S i) ->
      if_returns (Simplify.decl.Target_ocaml_int.Map.add i a m)
        (fun m' => ti_bindings S A m' = ti_bindings S A m ++ [(i, a)]);
  (* If [P i a] holds of what [f i a] answers at each binding [(i, a)] of
     [m], then [filtered_as P] relates the bindings of [m] to those of what
     [filter_map] answers (stdlib/map.ml). *)
  ti_filter_map :
    forall (A B : Type)
      (f : Simplify.decl.Target_ocaml_int.t -> A -> M (option B))
      (m : Simplify.decl.Target_ocaml_int.Map.t A)
      (P : Simplify.decl.Target_ocaml_int.t -> A -> option B -> Prop),
      (forall i a, In (i, a) (ti_bindings S A m) -> if_returns (f i a) (P i a))
      ->
      if_returns (Simplify.decl.Target_ocaml_int.Map.filter_map f m)
        (fun m' => filtered_as P (ti_bindings S A m) (ti_bindings S B m'));
  (* [get_singleton] answers the binding of a map that has exactly one, and
     [None] for any other map (algorithms/container_types.ml 228 to 233). *)
  ti_get_singleton :
    forall (A : Type) (m : Simplify.decl.Target_ocaml_int.Map.t A),
      if_returns (Simplify.decl.Target_ocaml_int.Map.get_singleton m)
        (fun answer =>
           match answer with
           | Some b => ti_bindings S A m = [b]
           | None => forall b, ti_bindings S A m <> [b]
           end);
  (* [fold] runs as [fold_bindings] on the bindings of the map
     (stdlib/map.ml, [fold], in increasing order). *)
  ti_fold :
    forall (A B : Type)
      (f : Simplify.decl.Target_ocaml_int.t -> A -> B -> M B)
      (m : Simplify.decl.Target_ocaml_int.Map.t A) (init : B)
      (n : nat) (st : ocaml_state),
      run (Simplify.decl.Target_ocaml_int.Map.fold f m init) n st
      = run (fold_bindings f (ti_bindings S A m) init) n st;
  (* [cardinal] answers the number of bindings (stdlib/map.ml,
     [cardinal]). *)
  ti_cardinal :
    forall (A : Type) (m : Simplify.decl.Target_ocaml_int.Map.t A),
      if_returns (Simplify.decl.Target_ocaml_int.Map.cardinal m)
        (fun c => c = Z.of_nat (length (ti_bindings S A m)));
  (* [SE.simplified_switch] makes a simplified expression that is a
     [Switch] with these fields and nothing around it
     (simplify/simplified_expr.ml 171 to 180). *)
  se_simplified_switch :
    forall arms dbg scrutinee scrutinee_ty shareable te cse,
      if_returns
        (Simplify.decl.Simplified_expr.simplified_switch arms dbg
           scrutinee scrutinee_ty shareable te cse)
        (fun se =>
           is_simplified_switch X se
             {| Simplify.decl.Simplified_expr.arms := arms;
                Simplify.decl.Simplified_expr.condition_dbg := dbg;
                Simplify.decl.Simplified_expr.scrutinee := scrutinee;
                Simplify.decl.Simplified_expr.scrutinee_ty :=
                  scrutinee_ty;
                Simplify.decl.Simplified_expr.shareable_constants :=
                  shareable;
                Simplify.decl.Simplified_expr.typing_env_before_switch :=
                  te;
                Simplify.decl.Simplified_expr.cse_before_switch := cse |});
  (* [SE.notify_removed] preserves the surrounding bindings, terminator and
     cold flag in [se_parts] (simplify/simplified_expr.ml 123 to 126). *)
  se_notify_removed :
    forall (r : Simplify.decl.Removed_operations.t)
      (se : Simplify.decl.Simplified_expr.t),
      if_returns (Simplify.decl.Simplified_expr.notify_removed r se)
        (fun se' =>
           let '(lets, terminator, _, is_cold) := se_parts X se in
           exists removed : Simplify.decl.Removed_operations.t,
             se_parts X se' = (lets, terminator, removed, is_cold));
  (* [Flambda2_types.this_naked_immediate] of a number gives a type that
     has as a reading the model's [this_naked_immediate] of its value. *)
  type_this_naked_immediate :
    forall i : Simplify.decl.Target_ocaml_int.t,
      if_returns (Simplify.decl.Flambda2_types.this_naked_immediate i)
        (fun ty =>
           type_reads R ty
             (FlambdaTypeGrammar.this_naked_immediate (ti_value S i)))
}.
